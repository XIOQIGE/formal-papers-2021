module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alba Cervera-Lierta, Mario Krenn, Alán
   Aspuru-Guzik, "Design of quantum optical experiments with logic artificial intelligence",
   arXiv:2109.13273, https://arxiv.org/abs/2109.13273, DOI:
   https://doi.org/10.22331/q-2022-10-13-836. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Semantics
public import CslibFrontier.Logics.Propositional.TseitinCNF
public import Papers.arxiv_2109_13273.GraphOptics

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Propositional Logic and SAT Encoding of Quantum State Preparation

Formalizes Section 3.1–3.2 (`main.tex:104-180`) of Cervera-Lierta, Krenn, and Aspuru-Guzik,
*"Design of quantum optical experiments with logic artificial intelligence"* (`arXiv:2109.13273`),
directly on `Cslib.Logic.PL.Proposition`, `Cslib.Logic.PL.CNF`, and the Tseitin transformation
`Cslib.Logic.PL.Proposition.tseitinCNF`.

## Main definitions

* `bigAnd`, `bigOr`: finite conjunction and disjunction combinators on `Cslib.Logic.PL.Proposition`.
* `signedBitDecode`: two-bit signed ternary encoding of `{-1, 0, 1}` (`main.tex:139`).
* `supportAssign`, `pmProp`, `coloringProp`, `stateProp`, `obstrProp`, `globalObstrProp`,
  `klausProp`, `klausCNF`: bi-chromatic logic encoding (Eqs. (4)-(9), `main.tex:143-176`) and its
  equisatisfiable Tseitin 3-CNF (`main.tex:119-121`).
* `literalObstrProp`, `literalGlobalObstrProp`: exact literal connectives written in
  `main.tex:162, 169` (for formal discrepancy witnesses).
* `monoSupportAssign`, `monoPmProp`, `monoColoringProp`, `monoStateProp`, `monoObstrProp`,
  `monoGlobalObstrProp`, `monoKlausProp`, `monoKlausCNF`: monochromatic specialization
  (`main.tex:188-198`).

## Main results

* `eval_literalObstrProp_eq_false`, `literal_obstr_counterexample_four`,
  `literal_globalObstr_counterexample`: compiling counterexamples to the literal outer connectives
  printed in Eq. `\label{eq:obstr}` (`main.tex:162`) and Eq. `\label{eq:final_obst}`
  (`main.tex:169`), paired with exact semantic characterizations of the repaired `obstrProp` and
  `globalObstrProp`.
* `satisfiable_klausCNF_iff`, `klausCNF_is_three_cnf`: Tseitin 3-CNF equisatisfiability and clause
  width bound `≤ 3`.
* `eval_klausProp_supportAssign_of_generatesState`, `not_generatesState_of_klausCNF_unsat` (and
  monochromatic counterparts): soundness of the SAT encoding (`main.tex:179`).
* `eval_klausProp_complete_eq_true`: complete bi-chromatic graph satisfiability for all
  `n = 2 * m ≥ 4` (`main.tex:179`).
* `exists_exactSupport_incompleteness`, `exists_global_incompleteness`: strict incompleteness of
  `K = true`, both for fixed edge support (`n = 4, d = 2`) and globally over all complex weights
  (`n = 4, d = 4`, `main.tex:179, 207`).
-/

public section

open Cslib.Logic.PL
open TauCeti

namespace Papers.arxiv_2109_13273

/-! ### 1. Finite Propositional Connectives and Signed-Bit Remark -/

/-- Finite conjunction `⋀_{A ∈ As} A` on `Cslib.Logic.PL.Proposition`. -/
def bigAnd {V : Type*} : List (Proposition V) → Proposition V
  | [] => Proposition.verum
  | A :: As => Proposition.and A (bigAnd As)

/-- Finite disjunction `⋁_{A ∈ As} A` on `Cslib.Logic.PL.Proposition`. -/
def bigOr {V : Type*} : List (Proposition V) → Proposition V
  | [] => Proposition.falsum
  | A :: As => Proposition.or A (bigOr As)

/-- Boolean evaluation of negation `A.neg`. -/
theorem eval_neg_bool {V : Type*} (σ : V → Bool) (A : Proposition V) :
    A.neg.eval σ = !A.eval σ := by
  simp only [Proposition.eval_imp_bool, Proposition.eval_bot_bool, Bool.or_false]

/-- Boolean evaluation of `Proposition.verum`. -/
theorem eval_verum_bool {V : Type*} (σ : V → Bool) :
    (Proposition.verum : Proposition V).eval σ = true := by
  simp only [Proposition.eval_imp_bool, Proposition.eval_bot_bool, Bool.not_false, Bool.or_false]

/-- Boolean semantics of `bigAnd`: true iff every conjunct evaluates to `true`. -/
theorem eval_bigAnd_eq_true_iff {V : Type*} (σ : V → Bool) (As : List (Proposition V)) :
    (bigAnd As).eval σ = true ↔ ∀ A ∈ As, A.eval σ = true := by
  induction As with
  | nil => simp [bigAnd]
  | cons A As ih =>
    simp only [bigAnd, Proposition.eval_and_bool, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp,
      ih]

/-- Boolean semantics of `bigOr`: true iff at least one disjunct evaluates to `true`. -/
theorem eval_bigOr_eq_true_iff {V : Type*} (σ : V → Bool) (As : List (Proposition V)) :
    (bigOr As).eval σ = true ↔ ∃ A ∈ As, A.eval σ = true := by
  induction As with
  | nil => simp [bigOr]
  | cons A As ih =>
    simp only [bigOr, Proposition.eval_or_bool, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp,
      ih]

/-- Two-bit sign-value representation of `{-1, 0, 1}` (`11_b ↦ -1`, `00_b ↦ 0`, `01_b ↦ 1`;
`main.tex:139`). -/
def signedBitDecode (signBit valueBit : Bool) : ℤ :=
  if valueBit then (if signBit then -1 else 1) else 0

/-- Verification of the three bit patterns `11_b, 00_b, 01_b` in `main.tex:139`. -/
theorem signedBitDecode_values :
    signedBitDecode true true = -1 ∧
      signedBitDecode false false = 0 ∧
      signedBitDecode false true = 1 := by
  decide

/-! ### 2. Bi-Chromatic Logic Encoding (`main.tex:141-178`) -/

/-- Support indicator assignment `σ_w(e) = true ↔ w(e) ≠ 0` of a complex bi-chromatic edge weight
assignment (`main.tex:136`). -/
noncomputable def supportAssign {n d : ℕ} (w : BichromaticWeight n d) :
    BichromaticEdge n d → Bool :=
  fun e ↦ @decide (w e ≠ 0) (Classical.propDecidable _)

/-- Characterization of `supportAssign`. -/
theorem supportAssign_eq_true_iff {n d : ℕ} (w : BichromaticWeight n d) (e : BichromaticEdge n d) :
    supportAssign w e = true ↔ w e ≠ 0 := by
  simp [supportAssign]

/-- Boolean clause `b_P(c) = ⋀_{e ∈ P(c)} e` for a single bi-chromatic perfect matching `P` with
vertex coloring `c` (Eq. (4), `main.tex:143`). -/
noncomputable def pmProp {n d : ℕ} (P : PerfectMatching (Fin n)) (c : VertexColoring n d) :
    Proposition (BichromaticEdge n d) :=
  bigAnd ((bichromaticMatchingEdges P c).toList.map Proposition.atom)

/-- `pmProp P c` evaluates to `true` iff every edge of `P(c)` is present under `σ`. -/
theorem eval_pmProp_eq_true_iff {n d : ℕ} (P : PerfectMatching (Fin n)) (c : VertexColoring n d)
    (σ : BichromaticEdge n d → Bool) :
    (pmProp P c).eval σ = true ↔ ∀ e ∈ bichromaticMatchingEdges P c, σ e = true := by
  rw [pmProp, eval_bigAnd_eq_true_iff]
  simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Proposition.eval_atom_bool]

/-- Under `supportAssign w`, `pmProp P c` is `true` iff `matchingWeight w P c ≠ 0`. -/
theorem eval_pmProp_supportAssign_iff {n d : ℕ} (w : BichromaticWeight n d)
    (P : PerfectMatching (Fin n)) (c : VertexColoring n d) :
    (pmProp P c).eval (supportAssign w) = true ↔ matchingWeight w P c ≠ 0 := by
  rw [eval_pmProp_eq_true_iff, matchingWeight_ne_zero_iff]
  simp only [supportAssign_eq_true_iff]

/-- Existence clause `B(c) = ⋁_{P ∈ ℳ_c} b_P(c)` requiring at least one active perfect matching
for vertex coloring `c` (Eq. (5), `main.tex:149`). -/
noncomputable def coloringProp {n d : ℕ} (c : VertexColoring n d) :
    Proposition (BichromaticEdge n d) :=
  bigOr ((Finset.univ : Finset (PerfectMatching (Fin n))).toList.map fun P ↦ pmProp P c)

/-- `coloringProp c` evaluates to `true` iff at least one perfect matching realizes `c` under
`σ`. -/
theorem eval_coloringProp_eq_true_iff {n d : ℕ} (c : VertexColoring n d)
    (σ : BichromaticEdge n d → Bool) :
    (coloringProp c).eval σ = true ↔ ∃ P : PerfectMatching (Fin n), (pmProp P c).eval σ = true := by
  rw [coloringProp, eval_bigOr_eq_true_iff]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, exists_exists_eq_and]

/-- Target-state clause `S = ⋀_{c ∈ C} B(c)` (Eq. `\label{eq:state_clause}`, `main.tex:153`). -/
noncomputable def stateProp {n d : ℕ} (target : Finset (VertexColoring n d)) :
    Proposition (BichromaticEdge n d) :=
  bigAnd (target.toList.map coloringProp)

/-- `stateProp target` holds iff every target vertex coloring `c ∈ target` has an active perfect
matching. -/
theorem eval_stateProp_eq_true_iff {n d : ℕ} (target : Finset (VertexColoring n d))
    (σ : BichromaticEdge n d → Bool) :
    (stateProp target).eval σ = true ↔
      ∀ c ∈ target, ∃ P : PerfectMatching (Fin n), (pmProp P c).eval σ = true := by
  rw [stateProp, eval_bigAnd_eq_true_iff]
  simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, eval_coloringProp_eq_true_iff]

/-- The single-PM indicator subformula `b_k(c) ∧ ⋀_{P ≠ k} ¬ b_P(c)` for a fixed matching `k`. -/
noncomputable def uniquePmAtProp {n d : ℕ} (c : VertexColoring n d)
    (k : PerfectMatching (Fin n)) : Proposition (BichromaticEdge n d) :=
  Proposition.and (pmProp k c)
    (bigAnd (((Finset.univ.erase k : Finset (PerfectMatching (Fin n))).toList).map
      fun P ↦ (pmProp P c).neg))

/-- `uniquePmAtProp c k` holds iff `k` is the unique active perfect matching for `c`. -/
theorem eval_uniquePmAtProp_eq_true_iff {n d : ℕ} (c : VertexColoring n d)
    (k : PerfectMatching (Fin n)) (σ : BichromaticEdge n d → Bool) :
    (uniquePmAtProp c k).eval σ = true ↔
      (pmProp k c).eval σ = true ∧ ∀ P : PerfectMatching (Fin n), P ≠ k →
        (pmProp P c).eval σ = false := by
  rw [uniquePmAtProp, Proposition.eval_and_bool, Bool.and_eq_true, eval_bigAnd_eq_true_iff]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_erase, Finset.mem_univ, and_true,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, eval_neg_bool, Bool.not_eq_true']

/-- Literal connective printed in Eq. `\label{eq:obstr}` (`main.tex:162`), using an outer
conjunction `⋀_{k ∈ ℳ}` instead of a disjunction `⋁_{k ∈ ℳ}`. -/
noncomputable def literalObstrProp {n d : ℕ} (c : VertexColoring n d) :
    Proposition (BichromaticEdge n d) :=
  bigAnd ((Finset.univ : Finset (PerfectMatching (Fin n))).toList.map (uniquePmAtProp c))

/-- Disproof of the literal Eq. `\label{eq:obstr}` (`main.tex:162`): whenever there are at least
two perfect matchings (every even `n = 2 * m ≥ 4`), `literalObstrProp c` evaluates identically to
`false` for every assignment `σ`. -/
theorem eval_literalObstrProp_eq_false {m d : ℕ} (hm : 2 ≤ m) (c : VertexColoring (2 * m) d)
    (σ : BichromaticEdge (2 * m) d → Bool) :
    (literalObstrProp c).eval σ = false := by
  have hcard : 2 ≤ Fintype.card (PerfectMatching (Fin (2 * m))) := by
    rw [card_perfectMatching_fin]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 : 2 * (2 + k) - 1 = 2 * k + 1 + 2 := by omega
    rw [h1, Nat.doubleFactorial_add_two]
    have hpos : 0 < Nat.doubleFactorial (2 * k + 1) := Nat.doubleFactorial_pos _
    exact le_trans (by omega : 2 ≤ 2 * k + 1 + 2)
      (Nat.le_mul_of_pos_right (2 * k + 1 + 2) hpos)
  obtain ⟨P₁, P₂, hne⟩ := Fintype.exists_pair_of_one_lt_card
    (by omega : 1 < Fintype.card (PerfectMatching (Fin (2 * m))))
  rw [Bool.eq_false_iff]
  intro htrue
  rw [literalObstrProp, eval_bigAnd_eq_true_iff] at htrue
  have h1 := htrue (uniquePmAtProp c P₁)
    (List.mem_map.2 ⟨P₁, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)
  have h2 := htrue (uniquePmAtProp c P₂)
    (List.mem_map.2 ⟨P₂, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)
  rw [eval_uniquePmAtProp_eq_true_iff] at h1 h2
  have hfalse := h1.2 P₂ hne.symm
  rw [h2.1] at hfalse
  exact Bool.noConfusion hfalse

/-- Repaired obstruction subclause `C(c) = ⋁_{k ∈ ℳ} (b_k(c) ∧ ⋀_{P ≠ k} ¬ b_P(c))`, matching the
prose specification in `main.tex:160, 165`: true iff `c` has a unique active perfect matching. -/
noncomputable def obstrProp {n d : ℕ} (c : VertexColoring n d) :
    Proposition (BichromaticEdge n d) :=
  bigOr ((Finset.univ : Finset (PerfectMatching (Fin n))).toList.map (uniquePmAtProp c))

/-- `obstrProp c` evaluates to `true` iff the number of active perfect matchings realizing `c`
equals `1`. -/
theorem eval_obstrProp_eq_true_iff {n d : ℕ} (c : VertexColoring n d)
    (σ : BichromaticEdge n d → Bool) :
    (obstrProp c).eval σ = true ↔
      (Finset.univ.filter fun P : PerfectMatching (Fin n) ↦ (pmProp P c).eval σ = true).card =
        1 := by
  rw [obstrProp, eval_bigOr_eq_true_iff, Finset.card_eq_one]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, exists_exists_eq_and,
    eval_uniquePmAtProp_eq_true_iff]
  constructor
  · rintro ⟨k, hk, hrest⟩
    refine ⟨k, ?_⟩
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hP
      by_contra hne
      have := hrest P hne
      rw [hP] at this
      exact Bool.noConfusion this
    · rintro rfl; exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, ?_⟩
    · have hmem : k ∈ Finset.univ.filter (fun P : PerfectMatching (Fin n) ↦
          (pmProp P c).eval σ = true) := by rw [hk]; simp
      exact (Finset.mem_filter.1 hmem).2
    · intro P hne
      rw [Bool.eq_false_iff]
      intro hP
      have hmem : P ∈ ({k} : Finset (PerfectMatching (Fin n))) := by
        rw [← hk]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩
      exact hne (Finset.mem_singleton.1 hmem)

/-- Concrete `n = 4, d = 2` witness (matching the 3-PM example in `main.tex:165`): on the
single-matching edge set `{e_{01}^{00}, e_{23}^{11}}`, the coloring `|0011⟩` has exactly one active
PM so repaired `obstrProp` evaluates to `true`, while literal `literalObstrProp` evaluates to
`false`. -/
theorem literal_obstr_counterexample_four :
    let c : VertexColoring 4 2 := ![0, 0, 1, 1]
    let σ : BichromaticEdge 4 2 → Bool := fun e ↦
      decide ((e.src = 0 ∧ e.dst = 1 ∧ e.srcColor = 0 ∧ e.dstColor = 0) ∨
              (e.src = 2 ∧ e.dst = 3 ∧ e.srcColor = 1 ∧ e.dstColor = 1))
    (obstrProp c).eval σ = true ∧ (literalObstrProp c).eval σ = false := by
  intro c σ
  refine ⟨?_, eval_literalObstrProp_eq_false (m := 2) (by omega) c σ⟩
  rw [eval_obstrProp_eq_true_iff]
  let pm0 : PerfectMatching (Fin 4) :=
    PerfectMatching.ofInvolutive (f := ![1, 0, 3, 2])
      (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)
  have hpm0 : ∀ i : Fin 4, pm0.val i = ![1, 0, 3, 2] i :=
    fun i ↦ PerfectMatching.ofInvolutive_apply _ _ i
  have hfilt : (Finset.univ.filter fun P : PerfectMatching (Fin 4) ↦
      (pmProp P c).eval σ = true) = {pm0} := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      eval_pmProp_eq_true_iff]
    constructor
    · intro hP
      have he0 : ∀ i : Fin 4, P.val i = pm0.val i := by
        have hne0 := P.apply_ne 0
        have hlt0 : (0 : Fin 4) < P.val 0 := Fin.pos_of_ne_zero hne0
        have hmem0 : (⟨0, P.val 0, hlt0, c 0, c (P.val 0)⟩ : BichromaticEdge 4 2) ∈
            bichromaticMatchingEdges P c := by
          rw [mem_bichromaticMatchingEdges_iff]; exact ⟨rfl, rfl, rfl⟩
        have hσ0 := hP _ hmem0
        simp only [σ, decide_eq_true_eq] at hσ0
        have hP0 : P.val 0 = 1 := by
          rcases hσ0 with ⟨_, hdst, _, _⟩ | ⟨hsrc, _, _, _⟩
          · exact hdst
          · exact absurd hsrc (by decide)
        have hP1 : P.val 1 = 0 := P.apply_eq_of_apply_eq hP0
        have hP2_ne0 : P.val 2 ≠ 0 := fun h ↦ by
          have := P.apply_eq_of_apply_eq h; rw [hP0] at this; exact absurd this (by decide)
        have hP2_ne1 : P.val 2 ≠ 1 := fun h ↦ by
          have := P.apply_eq_of_apply_eq h; rw [hP1] at this; exact absurd this (by decide)
        have hP2_ne2 : P.val 2 ≠ 2 := P.apply_ne 2
        have hP2 : P.val 2 = 3 := by
          have hlt := (P.val 2).isLt
          have h0 : (P.val 2).val ≠ 0 := fun h ↦ hP2_ne0 (Fin.ext h)
          have h1 : (P.val 2).val ≠ 1 := fun h ↦ hP2_ne1 (Fin.ext h)
          have h2 : (P.val 2).val ≠ 2 := fun h ↦ hP2_ne2 (Fin.ext h)
          exact Fin.ext (by omega)
        have hP3 : P.val 3 = 2 := P.apply_eq_of_apply_eq hP2
        intro i; fin_cases i <;> simp [hpm0, hP0, hP1, hP2, hP3]
      exact PerfectMatching.ext he0
    · rintro rfl e he
      rw [mem_bichromaticMatchingEdges_iff] at he
      rcases e with ⟨i, j, hij, a, b⟩
      simp only [hpm0, c] at he
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp_all [σ]
  rw [hfilt, Finset.card_singleton]

/-- Literal connective printed in Eq. `\label{eq:final_obst}` (`main.tex:169`), taking the negation
of a conjunction `¬ (⋀_{o ∈ O} C(o))` rather than a conjunction of negations `⋀_{o ∈ O} ¬ C(o)`. -/
noncomputable def literalGlobalObstrProp {n d : ℕ} (forbidden : Finset (VertexColoring n d)) :
    Proposition (BichromaticEdge n d) :=
  (bigAnd (forbidden.toList.map obstrProp)).neg

/-- Repaired global obstruction clause `C = ⋀_{o ∈ O} ¬ C(o)` (equivalently `¬ ⋁_{o ∈ O} C(o)`),
matching the prose requirement in `main.tex:172` that every forbidden coloring satisfies
`C(o) = false`. -/
noncomputable def globalObstrProp {n d : ℕ} (forbidden : Finset (VertexColoring n d)) :
    Proposition (BichromaticEdge n d) :=
  bigAnd (forbidden.toList.map fun o ↦ (obstrProp o).neg)

/-- `globalObstrProp forbidden` holds iff no forbidden coloring `o ∈ forbidden` has a unique active
perfect matching. -/
theorem eval_globalObstrProp_eq_true_iff {n d : ℕ} (forbidden : Finset (VertexColoring n d))
    (σ : BichromaticEdge n d → Bool) :
    (globalObstrProp forbidden).eval σ = true ↔
      ∀ o ∈ forbidden,
        (Finset.univ.filter fun P : PerfectMatching (Fin n) ↦
          (pmProp P o).eval σ = true).card ≠ 1 := by
  rw [globalObstrProp, eval_bigAnd_eq_true_iff]
  simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, eval_neg_bool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    eval_obstrProp_eq_true_iff]

/-- Disproof of the literal Eq. `\label{eq:final_obst}` (`main.tex:169`): when `|0011⟩` has a
unique active PM (`obstrProp = true`) and `|0101⟩` has `0` active PMs (`obstrProp = false`),
`literalGlobalObstrProp` evaluates to `true` even though a forbidden obstruction is violated,
while repaired `globalObstrProp` evaluates to `false`. -/
theorem literal_globalObstr_counterexample :
    let o₁ : VertexColoring 4 2 := ![0, 0, 1, 1]
    let o₂ : VertexColoring 4 2 := ![0, 1, 0, 1]
    let forbidden : Finset (VertexColoring 4 2) := {o₁, o₂}
    let σ : BichromaticEdge 4 2 → Bool := fun e ↦
      decide ((e.src = 0 ∧ e.dst = 1 ∧ e.srcColor = 0 ∧ e.dstColor = 0) ∨
              (e.src = 2 ∧ e.dst = 3 ∧ e.srcColor = 1 ∧ e.dstColor = 1))
    (literalGlobalObstrProp forbidden).eval σ = true ∧
      (globalObstrProp forbidden).eval σ = false := by
  intro o₁ o₂ forbidden σ
  have ho1 : (obstrProp o₁).eval σ = true := literal_obstr_counterexample_four.1
  have ho2 : (obstrProp o₂).eval σ = false := by
    rw [Bool.eq_false_iff, ne_eq, eval_obstrProp_eq_true_iff]
    have hempty : (Finset.univ.filter fun P : PerfectMatching (Fin 4) ↦
        (pmProp P o₂).eval σ = true) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro P hP
      rw [Finset.mem_filter, eval_pmProp_eq_true_iff] at hP
      have hlt0 : (0 : Fin 4) < P.val 0 := Fin.pos_of_ne_zero (P.apply_ne 0)
      have hmem0 : (⟨0, P.val 0, hlt0, o₂ 0, o₂ (P.val 0)⟩ : BichromaticEdge 4 2) ∈
          bichromaticMatchingEdges P o₂ := by
        rw [mem_bichromaticMatchingEdges_iff]; exact ⟨rfl, rfl, rfl⟩
      have hσ0 := hP.2 _ hmem0
      simp only [σ, decide_eq_true_eq] at hσ0
      rcases hσ0 with ⟨_, hdst, _, hdcol⟩ | ⟨hsrc, _, _, _⟩
      · rw [hdst] at hdcol; exact absurd hdcol (by decide)
      · exact absurd hsrc (by decide)
    rw [hempty, Finset.card_empty]
    omega
  constructor
  · rw [literalGlobalObstrProp, eval_neg_bool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      eval_bigAnd_eq_true_iff]
    intro hall
    have h2 := hall (obstrProp o₂)
      (List.mem_map.2 ⟨o₂, Finset.mem_toList.2 (by simp [forbidden]), rfl⟩)
    rw [ho2] at h2
    exact Bool.noConfusion h2
  · rw [Bool.eq_false_iff, ne_eq, globalObstrProp, eval_bigAnd_eq_true_iff]
    intro hall
    have h1 := hall (obstrProp o₁).neg
      (List.mem_map.2 ⟨o₁, Finset.mem_toList.2 (by simp [forbidden]), rfl⟩)
    rw [eval_neg_bool, ho1] at h1
    exact Bool.noConfusion h1

/-- Global bi-chromatic Klaus formula `K = S ∧ C` (Eq. `\label{eq:Klause}`, `main.tex:176`). -/
noncomputable def klausProp {n d : ℕ} (target : Finset (VertexColoring n d)) :
    Proposition (BichromaticEdge n d) :=
  Proposition.and (stateProp target) (globalObstrProp targetᶜ)

/-- Exact Boolean semantics of `klausProp`: every target coloring has at least one active PM, and
no forbidden coloring has a unique active PM. -/
theorem eval_klausProp_eq_true_iff {n d : ℕ} (target : Finset (VertexColoring n d))
    (σ : BichromaticEdge n d → Bool) :
    (klausProp target).eval σ = true ↔
      (∀ c ∈ target, ∃ P : PerfectMatching (Fin n), (pmProp P c).eval σ = true) ∧
      (∀ o ∉ target,
        (Finset.univ.filter fun P : PerfectMatching (Fin n) ↦
          (pmProp P o).eval σ = true).card ≠ 1) := by
  rw [klausProp, Proposition.eval_and_bool, Bool.and_eq_true, eval_stateProp_eq_true_iff,
    eval_globalObstrProp_eq_true_iff]
  simp

/-- Tseitin 3-CNF compilation of `klausProp` via `CslibFrontier` (`main.tex:119-121`). -/
noncomputable def klausCNF {n d : ℕ} (target : Finset (VertexColoring n d)) :
    CNF (BichromaticEdge n d ⊕ Proposition (BichromaticEdge n d)) :=
  (klausProp target).tseitinCNF

/-- Definitional identification of `klausCNF` as the Tseitin 3-CNF of `klausProp`. -/
theorem klausCNF_eq_tseitinCNF {n d : ℕ} (target : Finset (VertexColoring n d)) :
    klausCNF target = (klausProp target).tseitinCNF := by rfl

/-- `klausCNF target` is satisfiable iff `klausProp target` has a satisfying edge assignment. -/
theorem satisfiable_klausCNF_iff {n d : ℕ} (target : Finset (VertexColoring n d)) :
    (klausCNF target).Satisfiable ↔
      ∃ σ : BichromaticEdge n d → Bool, (klausProp target).eval σ = true :=
  Proposition.satisfiable_tseitinCNF_iff (klausProp target)

/-- Every clause of the Tseitin CNF `klausCNF target` is a `3`-clause (`k ≤ 3`, `main.tex:121`). -/
theorem klausCNF_is_three_cnf {n d : ℕ} (target : Finset (VertexColoring n d))
    {cl : Clause (BichromaticEdge n d ⊕ Proposition (BichromaticEdge n d))}
    (hcl : cl ∈ klausCNF target) : cl.length ≤ 3 :=
  Proposition.length_le_three_of_mem_tseitinCNF hcl

/-! ### 3. Monochromatic Logic Encoding (`main.tex:188-198`) -/

/-- Support indicator assignment `σ_w(e) = true ↔ w(e) ≠ 0` of a monochromatic edge weight. -/
noncomputable def monoSupportAssign {n d : ℕ} (w : MonochromaticWeight n d) :
    MonochromaticEdge n d → Bool :=
  fun e ↦ @decide (w e ≠ 0) (Classical.propDecidable _)

/-- Characterization of `monoSupportAssign`. -/
theorem monoSupportAssign_eq_true_iff {n d : ℕ} (w : MonochromaticWeight n d)
    (e : MonochromaticEdge n d) :
    monoSupportAssign w e = true ↔ w e ≠ 0 := by
  simp [monoSupportAssign]

/-- Boolean clause `b_P(c)` for a monochromatic perfect matching `P` realizing `c`. -/
noncomputable def monoPmProp {n d : ℕ} (P : PerfectMatching (Fin n)) (c : VertexColoring n d) :
    Proposition (MonochromaticEdge n d) :=
  bigAnd ((monoMatchingEdges P c).toList.map Proposition.atom)

/-- Semantics of `monoPmProp`. -/
theorem eval_monoPmProp_eq_true_iff {n d : ℕ} (P : PerfectMatching (Fin n))
    (c : VertexColoring n d) (σ : MonochromaticEdge n d → Bool) :
    (monoPmProp P c).eval σ = true ↔ ∀ e ∈ monoMatchingEdges P c, σ e = true := by
  rw [monoPmProp, eval_bigAnd_eq_true_iff]
  simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Proposition.eval_atom_bool]

/-- Under `monoSupportAssign w`, `monoPmProp P c` holds iff `monoMatchingWeight w P c ≠ 0`. -/
theorem eval_monoPmProp_supportAssign_iff {n d : ℕ} (w : MonochromaticWeight n d)
    (P : PerfectMatching (Fin n)) (c : VertexColoring n d) :
    (monoPmProp P c).eval (monoSupportAssign w) = true ↔ monoMatchingWeight w P c ≠ 0 := by
  rw [eval_monoPmProp_eq_true_iff, monoMatchingWeight_ne_zero_iff]
  simp only [monoSupportAssign_eq_true_iff]

/-- Existence clause `B(c)` over monochromatic perfect matchings compatible with `c`. -/
noncomputable def monoColoringProp {n d : ℕ} (c : VertexColoring n d) :
    Proposition (MonochromaticEdge n d) :=
  bigOr ((monoMatchings c).toList.map fun P ↦ monoPmProp P c)

/-- Target-state clause `S` for monochromatic edges. -/
noncomputable def monoStateProp {n d : ℕ} (target : Finset (VertexColoring n d)) :
    Proposition (MonochromaticEdge n d) :=
  bigAnd (target.toList.map monoColoringProp)

/-- Unique-PM obstruction subclause `C(c)` for monochromatic edges. -/
noncomputable def monoObstrProp {n d : ℕ} (c : VertexColoring n d) :
    Proposition (MonochromaticEdge n d) :=
  bigOr ((monoMatchings c).toList.map fun k ↦
    Proposition.and (monoPmProp k c)
      (bigAnd (((monoMatchings c).erase k).toList.map fun P ↦ (monoPmProp P c).neg)))

/-- Global obstruction clause `C = ⋀_{o ∈ O} ¬ C(o)` for monochromatic edges. -/
noncomputable def monoGlobalObstrProp {n d : ℕ} (forbidden : Finset (VertexColoring n d)) :
    Proposition (MonochromaticEdge n d) :=
  bigAnd (forbidden.toList.map fun o ↦ (monoObstrProp o).neg)

/-- Global monochromatic Klaus formula `K = S ∧ C` (`main.tex:190-192`). -/
noncomputable def monoKlausProp {n d : ℕ} (target : Finset (VertexColoring n d)) :
    Proposition (MonochromaticEdge n d) :=
  Proposition.and (monoStateProp target) (monoGlobalObstrProp targetᶜ)

/-- Tseitin 3-CNF compilation of `monoKlausProp`. -/
noncomputable def monoKlausCNF {n d : ℕ} (target : Finset (VertexColoring n d)) :
    CNF (MonochromaticEdge n d ⊕ Proposition (MonochromaticEdge n d)) :=
  (monoKlausProp target).tseitinCNF

/-- Definitional identification of `monoKlausCNF` as the Tseitin 3-CNF of `monoKlausProp`. -/
theorem monoKlausCNF_eq_tseitinCNF {n d : ℕ} (target : Finset (VertexColoring n d)) :
    monoKlausCNF target = (monoKlausProp target).tseitinCNF := by rfl

/-- `monoObstrProp c` holds iff `c` has a unique active monochromatic perfect matching. -/
theorem eval_monoObstrProp_eq_true_iff {n d : ℕ} (c : VertexColoring n d)
    (σ : MonochromaticEdge n d → Bool) :
    (monoObstrProp c).eval σ = true ↔
      ((monoMatchings c).filter fun P ↦ (monoPmProp P c).eval σ = true).card = 1 := by
  rw [monoObstrProp, eval_bigOr_eq_true_iff, Finset.card_eq_one]
  simp only [List.mem_map, Finset.mem_toList, exists_exists_and_eq_and, Proposition.eval_and_bool,
    Bool.and_eq_true, eval_bigAnd_eq_true_iff, Finset.mem_erase, forall_exists_index, and_imp]
  constructor
  · rintro ⟨k, hkM, hkT, hrest⟩
    refine ⟨k, ?_⟩
    ext P
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hPM, hPT⟩
      by_contra hne
      have hneg := hrest (monoPmProp P c).neg P hne hPM rfl
      rw [eval_neg_bool, hPT] at hneg
      exact Bool.noConfusion hneg
    · rintro rfl; exact ⟨hkM, hkT⟩
  · rintro ⟨k, hk⟩
    have hmem : k ∈ (monoMatchings c).filter (fun P ↦ (monoPmProp P c).eval σ = true) := by
      rw [hk]; simp
    obtain ⟨hkM, hkT⟩ := Finset.mem_filter.1 hmem
    refine ⟨k, hkM, hkT, ?_⟩
    rintro _ P hne hPM rfl
    rw [eval_neg_bool, Bool.not_eq_true', Bool.eq_false_iff]
    intro hPT
    have hP : P ∈ ({k} : Finset (PerfectMatching (Fin n))) := by
      rw [← hk]; exact Finset.mem_filter.2 ⟨hPM, hPT⟩
    exact hne (Finset.mem_singleton.1 hP)

/-- Exact Boolean semantics of `monoKlausProp`. -/
theorem eval_monoKlausProp_eq_true_iff {n d : ℕ} (target : Finset (VertexColoring n d))
    (σ : MonochromaticEdge n d → Bool) :
    (monoKlausProp target).eval σ = true ↔
      (∀ c ∈ target, ∃ P ∈ monoMatchings c, (monoPmProp P c).eval σ = true) ∧
      (∀ o ∉ target,
        ((monoMatchings o).filter fun P ↦ (monoPmProp P o).eval σ = true).card ≠ 1) := by
  rw [monoKlausProp, Proposition.eval_and_bool, Bool.and_eq_true, monoStateProp,
    eval_bigAnd_eq_true_iff, monoGlobalObstrProp, eval_bigAnd_eq_true_iff]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_compl, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, monoColoringProp, eval_bigOr_eq_true_iff, exists_exists_and_eq_and,
    eval_neg_bool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, eval_monoObstrProp_eq_true_iff]

/-- Equisatisfiability of `monoKlausCNF` and `monoKlausProp`. -/
theorem satisfiable_monoKlausCNF_iff {n d : ℕ} (target : Finset (VertexColoring n d)) :
    (monoKlausCNF target).Satisfiable ↔
      ∃ σ : MonochromaticEdge n d → Bool, (monoKlausProp target).eval σ = true :=
  Proposition.satisfiable_tseitinCNF_iff (monoKlausProp target)

/-! ### 4. Soundness, Complete-Graph SAT, and Incompleteness (`main.tex:179, 207`) -/

/-- **Soundness of the bi-chromatic logic encoding (`main.tex:179`)**: if a complex edge-weight
assignment `w` generates a target state `ψ` with support `target`, then its Boolean support
`supportAssign w` satisfies `klausProp target`. -/
theorem eval_klausProp_supportAssign_of_generatesState {n d : ℕ}
    {w : BichromaticWeight n d} {ψ : VertexColoring n d → ℂ}
    {target : Finset (VertexColoring n d)}
    (htarget : ∀ c, c ∈ target ↔ ψ c ≠ 0)
    (hgen : GeneratesState w ψ) :
    (klausProp target).eval (supportAssign w) = true := by
  rw [generatesState_iff] at hgen
  rw [eval_klausProp_eq_true_iff]
  refine ⟨fun c hc ↦ ?_, fun o ho hcard1 ↦ ?_⟩
  · have hnz : coloringWeight w c ≠ 0 := by rw [hgen c]; exact (htarget c).1 hc
    rw [coloringWeight_eq_sum] at hnz
    obtain ⟨P, _, hPnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    exact ⟨P, (eval_pmProp_supportAssign_iff w P c).2 hPnz⟩
  · have hzero : coloringWeight w o = 0 := by
      rw [hgen o]; by_contra hnz; exact ho ((htarget o).2 hnz)
    obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hcard1
    have hsum : coloringWeight w o = matchingWeight w k o := by
      rw [coloringWeight_eq_sum]
      refine Finset.sum_eq_single k (fun P _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)
      by_contra hPnz
      have hmem : P ∈ ({k} : Finset (PerfectMatching (Fin n))) := by
        rw [← hk]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (eval_pmProp_supportAssign_iff w P o).2 hPnz⟩
      exact hne (Finset.mem_singleton.1 hmem)
    have hknz : matchingWeight w k o ≠ 0 := by
      have hmem : k ∈ Finset.univ.filter (fun P : PerfectMatching (Fin n) ↦
          (pmProp P o).eval (supportAssign w) = true) := by rw [hk]; simp
      exact (eval_pmProp_supportAssign_iff w k o).1 (Finset.mem_filter.1 hmem).2
    exact hknz (hsum.symm.trans hzero)

/-- **UNSAT certificate soundness (`main.tex:179`)**: if `klausCNF target` is unsatisfiable, then
no bi-chromatic complex-weighted graph can generate `ψ`. -/
theorem not_generatesState_of_klausCNF_unsat {n d : ℕ}
    {ψ : VertexColoring n d → ℂ} {target : Finset (VertexColoring n d)}
    (htarget : ∀ c, c ∈ target ↔ ψ c ≠ 0)
    (hunsat : ¬ (klausCNF target).Satisfiable) :
    ∀ w : BichromaticWeight n d, ¬ GeneratesState w ψ :=
  fun w hgen ↦ hunsat ((satisfiable_klausCNF_iff target).2
    ⟨supportAssign w, eval_klausProp_supportAssign_of_generatesState htarget hgen⟩)

/-- **Soundness of the monochromatic logic encoding (`main.tex:190-192`)**: if a monochromatic
complex weight `w` generates `ψ` with support `target`, then `monoSupportAssign w` satisfies
`monoKlausProp target`. -/
theorem eval_monoKlausProp_supportAssign_of_monoGeneratesState {n d : ℕ}
    {w : MonochromaticWeight n d} {ψ : VertexColoring n d → ℂ}
    {target : Finset (VertexColoring n d)}
    (htarget : ∀ c, c ∈ target ↔ ψ c ≠ 0)
    (hgen : MonoGeneratesState w ψ) :
    (monoKlausProp target).eval (monoSupportAssign w) = true := by
  rw [monoGeneratesState_iff] at hgen
  rw [eval_monoKlausProp_eq_true_iff]
  refine ⟨fun c hc ↦ ?_, fun o ho hcard1 ↦ ?_⟩
  · have hnz : monoColoringWeight w c ≠ 0 := by rw [hgen c]; exact (htarget c).1 hc
    rw [monoColoringWeight_eq_sum] at hnz
    obtain ⟨P, hPM, hPnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    exact ⟨P, hPM, (eval_monoPmProp_supportAssign_iff w P c).2 hPnz⟩
  · have hzero : monoColoringWeight w o = 0 := by
      rw [hgen o]; by_contra hnz; exact ho ((htarget o).2 hnz)
    obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hcard1
    have hmemk : k ∈ (monoMatchings o).filter (fun P ↦
        (monoPmProp P o).eval (monoSupportAssign w) = true) := by rw [hk]; simp
    obtain ⟨hkM, hkT⟩ := Finset.mem_filter.1 hmemk
    have hsum : monoColoringWeight w o = monoMatchingWeight w k o := by
      rw [monoColoringWeight_eq_sum]
      refine Finset.sum_eq_single k (fun P hPM hne ↦ ?_) (fun h ↦ absurd hkM h)
      by_contra hPnz
      have hmem : P ∈ ({k} : Finset (PerfectMatching (Fin n))) := by
        rw [← hk]
        exact Finset.mem_filter.2 ⟨hPM, (eval_monoPmProp_supportAssign_iff w P o).2 hPnz⟩
      exact hne (Finset.mem_singleton.1 hmem)
    exact ((eval_monoPmProp_supportAssign_iff w k o).1 hkT) (hsum.symm.trans hzero)

/-- **Monochromatic UNSAT certificate soundness (`main.tex:192`)**: if `monoKlausCNF target` is
unsatisfiable, then no monochromatic complex-weighted graph can generate `ψ`. -/
theorem not_monoGeneratesState_of_monoKlausCNF_unsat {n d : ℕ}
    {ψ : VertexColoring n d → ℂ} {target : Finset (VertexColoring n d)}
    (htarget : ∀ c, c ∈ target ↔ ψ c ≠ 0)
    (hunsat : ¬ (monoKlausCNF target).Satisfiable) :
    ∀ w : MonochromaticWeight n d, ¬ MonoGeneratesState w ψ :=
  fun w hgen ↦ hunsat ((satisfiable_monoKlausCNF_iff target).2
    ⟨monoSupportAssign w, eval_monoKlausProp_supportAssign_of_monoGeneratesState htarget hgen⟩)

/-- **Complete-graph satisfiability (`main.tex:179`)**: for any even `n = 2 * m ≥ 4`, the complete
bi-chromatic graph `fun _ ↦ true` satisfies `klausProp target` for EVERY target support `target`. -/
theorem eval_klausProp_complete_eq_true {m d : ℕ} (hm : 2 ≤ m)
    (target : Finset (VertexColoring (2 * m) d)) :
    (klausProp target).eval (fun _ ↦ true) = true := by
  have hcard : 3 ≤ Fintype.card (PerfectMatching (Fin (2 * m))) := by
    rw [card_perfectMatching_fin]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 : 2 * (2 + k) - 1 = 2 * k + 1 + 2 := by omega
    rw [h1, Nat.doubleFactorial_add_two]
    have hpos : 0 < Nat.doubleFactorial (2 * k + 1) := Nat.doubleFactorial_pos _
    exact le_trans (by omega : 3 ≤ 2 * k + 1 + 2)
      (Nat.le_mul_of_pos_right (2 * k + 1 + 2) hpos)
  obtain ⟨P₀⟩ := Fintype.card_pos_iff.1
    (by omega : 0 < Fintype.card (PerfectMatching (Fin (2 * m))))
  rw [eval_klausProp_eq_true_iff]
  refine ⟨fun c _ ↦ ⟨P₀, (eval_pmProp_eq_true_iff P₀ c _).2 fun _ _ ↦ rfl⟩, fun o _ ↦ ?_⟩
  have hfilt : (Finset.univ.filter fun P : PerfectMatching (Fin (2 * m)) ↦
      (pmProp P o).eval (fun _ ↦ true) = true) = Finset.univ := by
    ext P
    simp [eval_pmProp_eq_true_iff]
  rw [hfilt, Finset.card_univ]
  omega

/-- **Exact-support incompleteness (`main.tex:179, 207`)**: there exist a target state `ψ` on
`n = 4, d = 2` and a Boolean edge assignment `σ` satisfying `klausProp` such that NO complex edge
weights with exact support `σ` can generate `ψ` (because the coupled cancellation equations force
the target amplitude to vanish). -/
theorem exists_exactSupport_incompleteness :
    ∃ (ψ : VertexColoring 4 2 → ℂ) (target : Finset (VertexColoring 4 2))
      (σ : BichromaticEdge 4 2 → Bool),
      (∀ c, c ∈ target ↔ ψ c ≠ 0) ∧
      (klausProp target).eval σ = true ∧
      ∀ w : BichromaticWeight 4 2, supportAssign w = σ → ¬ GeneratesState w ψ := by
  let c0000 : VertexColoring 4 2 := ![0, 0, 0, 0]
  let ψ : VertexColoring 4 2 → ℂ := fun c ↦ if c = c0000 then 1 else 0
  let target : Finset (VertexColoring 4 2) := {c0000}
  -- Turn on the 8 edges between `{0, 1}` (color `0`) and `{2, 3}` (color `0` or `1`).
  let σ : BichromaticEdge 4 2 → Bool := fun e ↦
    decide (((e.src = 0 ∨ e.src = 1) ∧ (e.dst = 2 ∨ e.dst = 3)) ∧ e.srcColor = 0)
  let pm0 : PerfectMatching (Fin 4) :=
    PerfectMatching.ofInvolutive (f := ![1, 0, 3, 2])
      (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)
  let pm1 : PerfectMatching (Fin 4) :=
    PerfectMatching.ofInvolutive (f := ![2, 3, 0, 1])
      (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)
  let pm2 : PerfectMatching (Fin 4) :=
    PerfectMatching.ofInvolutive (f := ![3, 2, 1, 0])
      (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)
  have hpm0 : ∀ i : Fin 4, pm0.val i = ![1, 0, 3, 2] i :=
    fun i ↦ PerfectMatching.ofInvolutive_apply _ _ i
  have hpm1 : ∀ i : Fin 4, pm1.val i = ![2, 3, 0, 1] i :=
    fun i ↦ PerfectMatching.ofInvolutive_apply _ _ i
  have hpm2 : ∀ i : Fin 4, pm2.val i = ![3, 2, 1, 0] i :=
    fun i ↦ PerfectMatching.ofInvolutive_apply _ _ i
  have h01 : pm0 ≠ pm1 := by
    intro h; have := congrArg (fun P : PerfectMatching (Fin 4) ↦ P.val 0) h
    simp [hpm0, hpm1] at this
  have h02 : pm0 ≠ pm2 := by
    intro h; have := congrArg (fun P : PerfectMatching (Fin 4) ↦ P.val 0) h
    simp [hpm0, hpm2] at this
  have h12 : pm1 ≠ pm2 := by
    intro h; have := congrArg (fun P : PerfectMatching (Fin 4) ↦ P.val 0) h
    simp [hpm1, hpm2] at this
  have hAllPM : (Finset.univ : Finset (PerfectMatching (Fin 4))) = {pm0, pm1, pm2} := by
    have hc3 : ({pm0, pm1, pm2} : Finset (PerfectMatching (Fin 4))).card = 3 := by
      simp [Finset.card_insert_of_notMem, h01, h02, h12]
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ, card_perfectMatching_four, hc3])).symm
  have hpm0_false (c : VertexColoring 4 2) : (pmProp pm0 c).eval σ = false := by
    rw [Bool.eq_false_iff, ne_eq, eval_pmProp_eq_true_iff]
    intro h
    have hmem : (⟨0, 1, by decide, c 0, c 1⟩ : BichromaticEdge 4 2) ∈
        bichromaticMatchingEdges pm0 c := by
      rw [mem_bichromaticMatchingEdges_iff]; exact ⟨by simp [hpm0], rfl, rfl⟩
    have := h _ hmem
    simp [σ] at this
  have hpm1_iff (c : VertexColoring 4 2) :
      (pmProp pm1 c).eval σ = true ↔ c 0 = 0 ∧ c 1 = 0 := by
    rw [eval_pmProp_eq_true_iff]
    constructor
    · intro h
      have h0 := h ⟨0, 2, by decide, c 0, c 2⟩
        (by rw [mem_bichromaticMatchingEdges_iff]; exact ⟨by simp [hpm1], rfl, rfl⟩)
      have h1 := h ⟨1, 3, by decide, c 1, c 3⟩
        (by rw [mem_bichromaticMatchingEdges_iff]; exact ⟨by simp [hpm1], rfl, rfl⟩)
      simp only [σ, decide_eq_true_eq] at h0 h1
      exact ⟨h0.2, h1.2⟩
    · rintro ⟨hc0, hc1⟩ ⟨i, j, hij, a, b⟩ he
      rw [mem_bichromaticMatchingEdges_iff] at he
      simp only [hpm1] at he
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp_all [σ]
  have hpm2_iff (c : VertexColoring 4 2) :
      (pmProp pm2 c).eval σ = true ↔ c 0 = 0 ∧ c 1 = 0 := by
    rw [eval_pmProp_eq_true_iff]
    constructor
    · intro h
      have h0 := h ⟨0, 3, by decide, c 0, c 3⟩
        (by rw [mem_bichromaticMatchingEdges_iff]; exact ⟨by simp [hpm2], rfl, rfl⟩)
      have h1 := h ⟨1, 2, by decide, c 1, c 2⟩
        (by rw [mem_bichromaticMatchingEdges_iff]; exact ⟨by simp [hpm2], rfl, rfl⟩)
      simp only [σ, decide_eq_true_eq] at h0 h1
      exact ⟨h0.2, h1.2⟩
    · rintro ⟨hc0, hc1⟩ ⟨i, j, hij, a, b⟩ he
      rw [mem_bichromaticMatchingEdges_iff] at he
      simp only [hpm2] at he
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp_all [σ]
  refine ⟨ψ, target, σ, fun c ↦ by simp [ψ, target], ?_, ?_⟩
  · rw [eval_klausProp_eq_true_iff]
    refine ⟨fun c hc ↦ ?_, fun o _ ↦ ?_⟩
    · rw [Finset.mem_singleton.1 hc]
      exact ⟨pm1, (hpm1_iff c0000).2 ⟨rfl, rfl⟩⟩
    · by_cases h01c : o 0 = 0 ∧ o 1 = 0
      · have hfilt : (Finset.univ.filter fun P : PerfectMatching (Fin 4) ↦
            (pmProp P o).eval σ = true) = {pm1, pm2} := by
          ext P
          have hmem : P ∈ ({pm0, pm1, pm2} : Finset (PerfectMatching (Fin 4))) := by
            rw [← hAllPM]; exact Finset.mem_univ P
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl
          · simp [hpm0_false, h01, h02]
          · simp [(hpm1_iff o).2 h01c]
          · simp [(hpm2_iff o).2 h01c]
        rw [hfilt, Finset.card_pair h12]
        omega
      · have hfilt : (Finset.univ.filter fun P : PerfectMatching (Fin 4) ↦
            (pmProp P o).eval σ = true) = ∅ := by
          ext P
          have hmem : P ∈ ({pm0, pm1, pm2} : Finset (PerfectMatching (Fin 4))) := by
            rw [← hAllPM]; exact Finset.mem_univ P
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl
          · simp [hpm0_false]
          · rw [hpm1_iff]; exact h01c
          · rw [hpm2_iff]; exact h01c
        rw [hfilt, Finset.card_empty]
        omega
  · intro w hsupp hgen
    rw [generatesState_iff] at hgen
    -- Compute `coloringWeight w ![0, 0, x, y]` for all `x, y : Fin 2`.
    have hcw (x y : Fin 2) :
        coloringWeight w (![0, 0, x, y] : VertexColoring 4 2) =
          w ⟨0, 2, by decide, 0, x⟩ * w ⟨1, 3, by decide, 0, y⟩ +
          w ⟨0, 3, by decide, 0, y⟩ * w ⟨1, 2, by decide, 0, x⟩ := by
      rw [coloringWeight_eq_sum, hAllPM, Finset.sum_insert (by simp [h01, h02]),
        Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
      have h0zero : matchingWeight w pm0 ![0, 0, x, y] = 0 := by
        by_contra hnz
        have htrue := (eval_pmProp_supportAssign_iff w pm0 ![0, 0, x, y]).2 hnz
        rw [hsupp, hpm0_false] at htrue
        exact Bool.noConfusion htrue
      have he1 : bichromaticMatchingEdges pm1 ![0, 0, x, y] =
          {⟨0, 2, by decide, 0, x⟩, ⟨1, 3, by decide, 0, y⟩} := by
        ext ⟨i, j, hij, a, b⟩
        rw [mem_bichromaticMatchingEdges_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton, BichromaticEdge.mk.injEq, hpm1]
        fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
      have he2 : bichromaticMatchingEdges pm2 ![0, 0, x, y] =
          {⟨0, 3, by decide, 0, y⟩, ⟨1, 2, by decide, 0, x⟩} := by
        ext ⟨i, j, hij, a, b⟩
        rw [mem_bichromaticMatchingEdges_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton, BichromaticEdge.mk.injEq, hpm2]
        fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
      have hne1 : (⟨0, 2, by decide, 0, x⟩ : BichromaticEdge 4 2) ≠ ⟨1, 3, by decide, 0, y⟩ := by
        intro h; have h0 := congrArg BichromaticEdge.src h; dsimp at h0; exact absurd h0 (by decide)
      have hne2 : (⟨0, 3, by decide, 0, y⟩ : BichromaticEdge 4 2) ≠ ⟨1, 2, by decide, 0, x⟩ := by
        intro h; have h0 := congrArg BichromaticEdge.src h; dsimp at h0; exact absurd h0 (by decide)
      rw [h0zero, zero_add, matchingWeight_eq_prod, he1, Finset.prod_pair hne1,
        matchingWeight_eq_prod, he2, Finset.prod_pair hne2]
    have heq01 : w ⟨0, 2, by decide, 0, 0⟩ * w ⟨1, 3, by decide, 0, 1⟩ +
        w ⟨0, 3, by decide, 0, 1⟩ * w ⟨1, 2, by decide, 0, 0⟩ = 0 := by
      have hne : (![0, 0, 0, 1] : VertexColoring 4 2) ≠ c0000 := by
        intro h; exact absurd (congrFun h 3) (by decide)
      simpa [hcw 0 1, ψ, hne] using hgen ![0, 0, 0, 1]
    have heq10 : w ⟨0, 2, by decide, 0, 1⟩ * w ⟨1, 3, by decide, 0, 0⟩ +
        w ⟨0, 3, by decide, 0, 0⟩ * w ⟨1, 2, by decide, 0, 1⟩ = 0 := by
      have hne : (![0, 0, 1, 0] : VertexColoring 4 2) ≠ c0000 := by
        intro h; exact absurd (congrFun h 2) (by decide)
      simpa [hcw 1 0, ψ, hne] using hgen ![0, 0, 1, 0]
    have heq11 : w ⟨0, 2, by decide, 0, 1⟩ * w ⟨1, 3, by decide, 0, 1⟩ +
        w ⟨0, 3, by decide, 0, 1⟩ * w ⟨1, 2, by decide, 0, 1⟩ = 0 := by
      have hne : (![0, 0, 1, 1] : VertexColoring 4 2) ≠ c0000 := by
        intro h; exact absurd (congrFun h 2) (by decide)
      simpa [hcw 1 1, ψ, hne] using hgen ![0, 0, 1, 1]
    have heq00 : w ⟨0, 2, by decide, 0, 0⟩ * w ⟨1, 3, by decide, 0, 0⟩ +
        w ⟨0, 3, by decide, 0, 0⟩ * w ⟨1, 2, by decide, 0, 0⟩ = 1 := by
      simpa [hcw 0 0, ψ, c0000] using hgen c0000
    have hnz_a1 : w ⟨0, 2, by decide, 0, 1⟩ ≠ 0 := by
      rw [← supportAssign_eq_true_iff, hsupp]; decide
    have hnz_b1 : w ⟨1, 3, by decide, 0, 1⟩ ≠ 0 := by
      rw [← supportAssign_eq_true_iff, hsupp]; decide
    have hcancel_alg : ∀ (a0 a1 b0 b1 c0 c1 d0 d1 : ℂ),
        a0 * b1 + c1 * d0 = 0 → a1 * b0 + c0 * d1 = 0 → a1 * b1 + c1 * d1 = 0 →
        (a0 * b0 + c0 * d0) * (a1 * b1) = 0 := by
      intro a0 a1 b0 b1 c0 c1 d0 d1 h1 h2 h3
      have h1' : a0 * b1 = -(c1 * d0) := eq_neg_of_add_eq_zero_left h1
      have h2' : a1 * b0 = -(c0 * d1) := eq_neg_of_add_eq_zero_left h2
      have h3' : a1 * b1 = -(c1 * d1) := eq_neg_of_add_eq_zero_left h3
      calc (a0 * b0 + c0 * d0) * (a1 * b1)
          = (a0 * b1) * (a1 * b0) + (c0 * d0) * (a1 * b1) := by ring
        _ = (-(c1 * d0)) * (-(c0 * d1)) + (c0 * d0) * (-(c1 * d1)) := by rw [h1', h2', h3']
        _ = 0 := by ring
    have hprod_zero := hcancel_alg _ _ _ _ _ _ _ _ heq01 heq10 heq11
    rw [heq00, one_mul] at hprod_zero
    exact mul_ne_zero hnz_a1 hnz_b1 hprod_zero

/-- Helper: any two linear equations in three complex unknowns have a nontrivial solution. -/
private theorem exists_nontrivial_orthogonal_two (v₁ v₂ v₃ p₁ p₂ p₃ : ℂ) :
    ∃ x₁ x₂ x₃ : ℂ, (x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) ∧
      x₁ * v₁ + x₂ * v₂ + x₃ * v₃ = 0 ∧ x₁ * p₁ + x₂ * p₂ + x₃ * p₃ = 0 := by
  let d₁ : ℂ := v₂ * p₃ - v₃ * p₂
  let d₂ : ℂ := v₃ * p₁ - v₁ * p₃
  let d₃ : ℂ := v₁ * p₂ - v₂ * p₁
  by_cases hd : d₁ ≠ 0 ∨ d₂ ≠ 0 ∨ d₃ ≠ 0
  · exact ⟨d₁, d₂, d₃, hd, by dsimp [d₁, d₂, d₃]; ring, by dsimp [d₁, d₂, d₃]; ring⟩
  · push Not at hd
    obtain ⟨hd1, hd2, hd3⟩ := hd
    by_cases hv : v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hv
      by_cases hp1 : p₁ = 0
      · exact ⟨1, 0, 0, Or.inl one_ne_zero, by ring, by simp [hp1]⟩
      · exact ⟨-p₂, p₁, 0, Or.inr (Or.inl hp1), by ring, by ring⟩
    · by_cases hv1 : v₁ ≠ 0
      · refine ⟨-v₂, v₁, 0, Or.inr (Or.inl hv1), by ring, ?_⟩
        calc -v₂ * p₁ + v₁ * p₂ + 0 * p₃ = v₁ * p₂ - v₂ * p₁ := by ring
          _ = 0 := hd3
      · push Not at hv1
        by_cases hv2 : v₂ ≠ 0
        · refine ⟨1, 0, 0, Or.inl one_ne_zero, by simp [hv1], ?_⟩
          have hp1 : p₁ = 0 := by
            have h : v₂ * p₁ = 0 := by
              have := sub_eq_zero.1 hd3; rw [hv1, zero_mul] at this; exact this.symm
            exact (mul_eq_zero.1 h).resolve_left hv2
          simp [hp1]
        · push Not at hv2
          have hv3 : v₃ ≠ 0 := fun h3 ↦ hv ⟨hv1, hv2, h3⟩
          refine ⟨1, 0, 0, Or.inl one_ne_zero, by simp [hv1], ?_⟩
          have hp1 : p₁ = 0 := by
            have h : v₃ * p₁ = 0 := by
              have := sub_eq_zero.1 hd2; rw [hv1, zero_mul] at this; exact this
            exact (mul_eq_zero.1 h).resolve_left hv3
          simp [hp1]

/-- **Global incompleteness (`main.tex:179`)**: there exists a concrete target state `ψ` on
`n = 4, d = 4` for which `klausCNF` IS satisfiable (witnessed by the complete graph), yet NO
bi-chromatic complex-weighted graph can generate `ψ` (because any linear combination cancelling
the `e_{23}` slice has rank `≤ 2`, whereas the diagonal difference slices have rank `≥ 3`). -/
theorem exists_global_incompleteness :
    ∃ (ψ : VertexColoring 4 4 → ℂ) (target : Finset (VertexColoring 4 4)),
      (∀ c, c ∈ target ↔ ψ c ≠ 0) ∧
      (klausCNF target).Satisfiable ∧
      ∀ w : BichromaticWeight 4 4, ¬ GeneratesState w ψ := by
  let ψ : VertexColoring 4 4 → ℂ := fun c ↦
    if c 0 = 0 ∧ c 1 = 0 ∧ c 2 = c 3 then 1
    else if c 0 = 1 ∧ c 1 = 0 ∧ c 2 = c 3 then ((c 2).val + 1 : ℂ)
    else 0
  let target : Finset (VertexColoring 4 4) :=
    Finset.univ.filter fun c ↦ (c 0 = 0 ∨ c 0 = 1) ∧ c 1 = 0 ∧ c 2 = c 3
  have htarget : ∀ c, c ∈ target ↔ ψ c ≠ 0 := by
    intro c
    simp only [target, Finset.mem_filter, Finset.mem_univ, true_and, ψ]
    by_cases h0 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = c 3
    · simp [h0]
    · by_cases h1 : c 0 = 1 ∧ c 1 = 0 ∧ c 2 = c 3
      · simp only [h0, ↓reduceIte]
        simp only [h1, or_true, and_self, ↓reduceIte, true_iff]
        exact_mod_cast Nat.succ_ne_zero (c 3).val
      · simp only [h0, ↓reduceIte, h1, ne_eq, not_true_eq_false, iff_false, not_and]
        rintro (hc0 | hc0) hc1 h23
        · exact h0 ⟨hc0, hc1, h23⟩
        · exact h1 ⟨hc0, hc1, h23⟩
  refine ⟨ψ, target, htarget,
    (satisfiable_klausCNF_iff target).2 ⟨fun _ ↦ true, eval_klausProp_complete_eq_true (m := 2)
      (by omega) target⟩, ?_⟩
  intro w hgen
  rw [generatesState_iff] at hgen
  -- Explicit formula for `coloringWeight w ![a, 0, j, k]` via the 3 PMs of `Fin 4`.
  let pm0 : PerfectMatching (Fin 4) :=
    PerfectMatching.ofInvolutive (f := ![1, 0, 3, 2])
      (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)
  let pm1 : PerfectMatching (Fin 4) :=
    PerfectMatching.ofInvolutive (f := ![2, 3, 0, 1])
      (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)
  let pm2 : PerfectMatching (Fin 4) :=
    PerfectMatching.ofInvolutive (f := ![3, 2, 1, 0])
      (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)
  have hpm0 : ∀ i : Fin 4, pm0.val i = ![1, 0, 3, 2] i :=
    fun i ↦ PerfectMatching.ofInvolutive_apply _ _ i
  have hpm1 : ∀ i : Fin 4, pm1.val i = ![2, 3, 0, 1] i :=
    fun i ↦ PerfectMatching.ofInvolutive_apply _ _ i
  have hpm2 : ∀ i : Fin 4, pm2.val i = ![3, 2, 1, 0] i :=
    fun i ↦ PerfectMatching.ofInvolutive_apply _ _ i
  have h01 : pm0 ≠ pm1 := by
    intro h; have := congrArg (fun P : PerfectMatching (Fin 4) ↦ P.val 0) h
    simp [hpm0, hpm1] at this
  have h02 : pm0 ≠ pm2 := by
    intro h; have := congrArg (fun P : PerfectMatching (Fin 4) ↦ P.val 0) h
    simp [hpm0, hpm2] at this
  have h12 : pm1 ≠ pm2 := by
    intro h; have := congrArg (fun P : PerfectMatching (Fin 4) ↦ P.val 0) h
    simp [hpm1, hpm2] at this
  have hAllPM : (Finset.univ : Finset (PerfectMatching (Fin 4))) = {pm0, pm1, pm2} := by
    have hc3 : ({pm0, pm1, pm2} : Finset (PerfectMatching (Fin 4))).card = 3 := by
      simp [Finset.card_insert_of_notMem, h01, h02, h12]
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ, card_perfectMatching_four, hc3])).symm
  have hcw (a j k : Fin 4) :
      coloringWeight w (![a, 0, j, k] : VertexColoring 4 4) =
        w ⟨0, 1, by decide, a, 0⟩ * w ⟨2, 3, by decide, j, k⟩ +
        w ⟨0, 2, by decide, a, j⟩ * w ⟨1, 3, by decide, 0, k⟩ +
        w ⟨0, 3, by decide, a, k⟩ * w ⟨1, 2, by decide, 0, j⟩ := by
    rw [coloringWeight_eq_sum, hAllPM, Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    have he0 : bichromaticMatchingEdges pm0 ![a, 0, j, k] =
        {⟨0, 1, by decide, a, 0⟩, ⟨2, 3, by decide, j, k⟩} := by
      ext ⟨i₁, i₂, hij, c₁, c₂⟩
      rw [mem_bichromaticMatchingEdges_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, BichromaticEdge.mk.injEq, hpm0]
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all [Fin.lt_def]
    have he1 : bichromaticMatchingEdges pm1 ![a, 0, j, k] =
        {⟨0, 2, by decide, a, j⟩, ⟨1, 3, by decide, 0, k⟩} := by
      ext ⟨i₁, i₂, hij, c₁, c₂⟩
      rw [mem_bichromaticMatchingEdges_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, BichromaticEdge.mk.injEq, hpm1]
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all [Fin.lt_def]
    have he2 : bichromaticMatchingEdges pm2 ![a, 0, j, k] =
        {⟨0, 3, by decide, a, k⟩, ⟨1, 2, by decide, 0, j⟩} := by
      ext ⟨i₁, i₂, hij, c₁, c₂⟩
      rw [mem_bichromaticMatchingEdges_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, BichromaticEdge.mk.injEq, hpm2]
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all [Fin.lt_def]
    have hne0 : (⟨0, 1, by decide, a, 0⟩ : BichromaticEdge 4 4) ≠ ⟨2, 3, by decide, j, k⟩ := by
      intro h; have h0 := congrArg BichromaticEdge.src h; dsimp at h0; exact absurd h0 (by decide)
    have hne1 : (⟨0, 2, by decide, a, j⟩ : BichromaticEdge 4 4) ≠ ⟨1, 3, by decide, 0, k⟩ := by
      intro h; have h0 := congrArg BichromaticEdge.src h; dsimp at h0; exact absurd h0 (by decide)
    have hne2 : (⟨0, 3, by decide, a, k⟩ : BichromaticEdge 4 4) ≠ ⟨1, 2, by decide, 0, j⟩ := by
      intro h; have h0 := congrArg BichromaticEdge.src h; dsimp at h0; exact absurd h0 (by decide)
    rw [matchingWeight_eq_prod, he0, Finset.prod_pair hne0, matchingWeight_eq_prod, he1,
      Finset.prod_pair hne1, matchingWeight_eq_prod, he2, Finset.prod_pair hne2, add_assoc]
  -- Eliminate the shared `w ⟨2, 3, _, j, k⟩` term via a nontrivial `(α, β)` combination.
  let lam0 : ℂ := w ⟨0, 1, by decide, 0, 0⟩
  let lam1 : ℂ := w ⟨0, 1, by decide, 1, 0⟩
  have hcomb : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α * lam0 + β * lam1 = 0 := by
    by_cases h0 : lam0 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h0]⟩
    · exact ⟨-lam1, lam0, Or.inr h0, by ring⟩
  obtain ⟨α, β, hαβ, hcancel⟩ := hcomb
  let U : Fin 4 → ℂ := fun j ↦ α * w ⟨0, 2, by decide, 0, j⟩ + β * w ⟨0, 2, by decide, 1, j⟩
  let v : Fin 4 → ℂ := fun k ↦ w ⟨1, 3, by decide, 0, k⟩
  let P : Fin 4 → ℂ := fun k ↦ α * w ⟨0, 3, by decide, 0, k⟩ + β * w ⟨0, 3, by decide, 1, k⟩
  let q : Fin 4 → ℂ := fun j ↦ w ⟨1, 2, by decide, 0, j⟩
  let D : Fin 4 → ℂ := fun j ↦ α + β * ((j.val : ℂ) + 1)
  have hrank2 : ∀ j k : Fin 4, (if j = k then D j else 0) = U j * v k + q j * P k := by
    intro j k
    have h0 := hgen ![0, 0, j, k]
    have h1 := hgen ![1, 0, j, k]
    rw [hcw 0 j k] at h0
    rw [hcw 1 j k] at h1
    have hψ0 : ψ ![0, 0, j, k] = if j = k then 1 else 0 := by
      by_cases hjk : j = k <;> simp [ψ, hjk]
    have hψ1 : ψ ![1, 0, j, k] = if j = k then ((j.val : ℂ) + 1) else 0 := by
      by_cases hjk : j = k <;> simp [ψ, hjk]
    have hlin : α * ψ ![0, 0, j, k] + β * ψ ![1, 0, j, k] =
        (α * lam0 + β * lam1) * w ⟨2, 3, by decide, j, k⟩ + U j * v k + q j * P k := by
      dsimp only [lam0, lam1, U, v, P, q]
      rw [← h0, ← h1]
      ring
    rw [hcancel, zero_mul, zero_add, hψ0, hψ1] at hlin
    by_cases hjk : j = k
    · simp only [hjk, ↓reduceIte, mul_one, D] at hlin ⊢; exact hlin
    · simp only [hjk, ↓reduceIte, mul_zero, add_zero] at hlin ⊢; exact hlin
  -- At most one `k : Fin 4` can satisfy `D k = 0`, so some triple of distinct indices in `Fin 4`
  -- has all three `D k_i ≠ 0`.
  have htriple : ∃ k₁ k₂ k₃ : Fin 4,
      k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧ D k₁ ≠ 0 ∧ D k₂ ≠ 0 ∧ D k₃ ≠ 0 := by
    have huniq : ∀ i j : Fin 4, D i = 0 → D j = 0 → i = j := by
      intro i j hi hj
      by_cases hβ : β = 0
      · have hα : α ≠ 0 := hαβ.resolve_right (not_not.2 hβ)
        simp only [D, hβ, zero_mul, add_zero] at hi
        exact absurd hi hα
      · have hsub : β * ((i.val : ℂ) - (j.val : ℂ)) = 0 := by
          dsimp only [D] at hi hj
          calc β * ((i.val : ℂ) - (j.val : ℂ))
              = (α + β * ((i.val : ℂ) + 1)) - (α + β * ((j.val : ℂ) + 1)) := by ring
            _ = 0 - 0 := by rw [hi, hj]
            _ = 0 := sub_self 0
        have hij : (i.val : ℂ) = (j.val : ℂ) :=
          sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_left hβ)
        exact Fin.ext (Nat.cast_injective hij)
    by_cases h0 : D 0 = 0
    · refine ⟨1, 2, 3, by decide, by decide, by decide, ?_, ?_, ?_⟩
      · intro h; exact absurd (huniq 0 1 h0 h) (by decide)
      · intro h; exact absurd (huniq 0 2 h0 h) (by decide)
      · intro h; exact absurd (huniq 0 3 h0 h) (by decide)
    · by_cases h1 : D 1 = 0
      · refine ⟨0, 2, 3, by decide, by decide, by decide, h0, ?_, ?_⟩
        · intro h; exact absurd (huniq 1 2 h1 h) (by decide)
        · intro h; exact absurd (huniq 1 3 h1 h) (by decide)
      · by_cases h2 : D 2 = 0
        · refine ⟨0, 1, 3, by decide, by decide, by decide, h0, h1, ?_⟩
          intro h; exact absurd (huniq 2 3 h2 h) (by decide)
        · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1, h2⟩
  obtain ⟨k₁, k₂, k₃, h12k, h13k, h23k, hD1, hD2, hD3⟩ := htriple
  obtain ⟨x₁, x₂, x₃, hxnz, hxv, hxP⟩ :=
    exists_nontrivial_orthogonal_two (v k₁) (v k₂) (v k₃) (P k₁) (P k₂) (P k₃)
  have hzero (j : Fin 4) :
      x₁ * (if j = k₁ then D j else 0) +
      x₂ * (if j = k₂ then D j else 0) +
      x₃ * (if j = k₃ then D j else 0) = 0 := by
    rw [hrank2 j k₁, hrank2 j k₂, hrank2 j k₃]
    calc x₁ * (U j * v k₁ + q j * P k₁) + x₂ * (U j * v k₂ + q j * P k₂) +
          x₃ * (U j * v k₃ + q j * P k₃)
        = U j * (x₁ * v k₁ + x₂ * v k₂ + x₃ * v k₃) +
          q j * (x₁ * P k₁ + x₂ * P k₂ + x₃ * P k₃) := by ring
      _ = 0 := by rw [hxv, hxP]; ring
  have hx1 : x₁ = 0 := by
    have := hzero k₁
    simp only [↓reduceIte, h12k, h13k, mul_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hD1
  have hx2 : x₂ = 0 := by
    have := hzero k₂
    simp only [↓reduceIte, h12k.symm, h23k, mul_zero, zero_add, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hD2
  have hx3 : x₃ = 0 := by
    have := hzero k₃
    simp only [↓reduceIte, h13k.symm, h23k.symm, mul_zero, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_right hD3
  rcases hxnz with h | h | h
  · exact h hx1
  · exact h hx2
  · exact h hx3

end Papers.arxiv_2109_13273
