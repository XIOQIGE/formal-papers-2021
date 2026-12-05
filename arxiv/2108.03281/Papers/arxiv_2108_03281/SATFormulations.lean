module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Lorna Treffert, James
   Ostrowski, Phillip C. Lotshaw, Travis S. Humble, George Siopsis, "Globally optimizing QAOA
   circuit depth for constrained optimization problems", arXiv:2108.03281,
   https://arxiv.org/abs/2108.03281. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2108_03281.QAOA

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear and Product Formulations of 3-SAT

Formalizes Section 2.3 (`main.tex:139-233`) of `arXiv:2108.03281` on top of `Cslib.Logic.PL.CNF`:

- `ThreeClause V`: a 3-SAT clause with three pairwise distinct variables, embedding into
  `Cslib.Logic.PL.Clause V`.
- **Linear formulation (`main.tex:144-188`)**:
  - Constrained Max-3-SAT equivalence (Eqs. 4–6).
  - Counterexamples to the literal contrapositive sign/constant in `main.tex:166` and
    `main.tex:270`, paired with the sharp repaired penalty residual achieving exact Max-3-SAT
    equivalence with `3 |C|` ancillary qubits and the identical derived graph.
  - `linearDerivedGraph`: exact degrees `deg(z_c) = 5`, `deg(δ_{c,k}) = 5`, counterexample to the
    unrestricted integer sum in `main.tex:184`, repaired exact formula for `deg(x_i)`, bounds
    `3 |C_{x_i}| ≤ deg(x_i) ≤ 5 |C_{x_i}|`, maximum degree `max_i deg(x_i)` (when `C` is nonempty),
    and Vizing QAOA circuit depth `Δ + 1` or `Δ + 2`.
- **Product formulation (`main.tex:189-233`)**:
  - Exact equivalence of `∑_c ∏_{TRUE_c} (1 - x_i) ∏_{FALSE_c} x_i` with `CNF.countUnsat` and
    satisfiability.
  - Product derived hypergraph `productDerivedHypergraph`.
  - **Table 1 (`tab:3SATdegrees`, `main.tex:199-232`)**: polynomial expansions and unsubstituted
    2-variable degree contributions for all 6 clause sign patterns.
-/

public section

namespace Papers.arxiv_2108_03281

open Finset Cslib.Logic.PL
open scoped Hypergraph

/-- Boolean-to-integer indicator (`true ↦ 1`, `false ↦ 0`). -/
def boolInt (b : Bool) : ℤ := if b then 1 else 0

/-- `boolInt true = 1`. -/
@[simp] theorem boolInt_true : boolInt true = 1 := by simp [boolInt]

/-- `boolInt false = 0`. -/
@[simp] theorem boolInt_false : boolInt false = 0 := by simp [boolInt]

/-- Boolean-to-real indicator (`true ↦ 1`, `false ↦ 0`). -/
def boolReal (b : Bool) : ℝ := if b then 1 else 0

/-- `boolReal true = 1`. -/
@[simp] theorem boolReal_true : boolReal true = 1 := by simp [boolReal]

/-- `boolReal false = 0`. -/
@[simp] theorem boolReal_false : boolReal false = 0 := by simp [boolReal]

/-- A 3-SAT clause over variable type `V` consisting of three literals on pairwise distinct
variables (`main.tex:141`). Polarity `true` means positive literal `x_i`; `false` means negated
literal `¬ x_i`. -/
@[ext]
structure ThreeClause (V : Type*) where
  /-- First literal. -/
  lit₁ : Literal V
  /-- Second literal. -/
  lit₂ : Literal V
  /-- Third literal. -/
  lit₃ : Literal V
  /-- First and second variables are distinct. -/
  ne₁₂ : lit₁.1 ≠ lit₂.1
  /-- First and third variables are distinct. -/
  ne₁₃ : lit₁.1 ≠ lit₃.1
  /-- Second and third variables are distinct. -/
  ne₂₃ : lit₂.1 ≠ lit₃.1

namespace ThreeClause

variable {V : Type*}

/-- Embed a `ThreeClause V` as a canonical `Cslib.Logic.PL.Clause V`. -/
def toClause (c : ThreeClause V) : Clause V := [c.lit₁, c.lit₂, c.lit₃]

/-- The 3-element set of variables occurring in `c`. -/
def vars [DecidableEq V] (c : ThreeClause V) : Finset V :=
  {c.lit₁.1, c.lit₂.1, c.lit₃.1}

/-- Membership in `c.vars` characterizes the three literal variables of `c`. -/
theorem mem_vars_iff [DecidableEq V] {c : ThreeClause V} {v : V} :
    v ∈ c.vars ↔ v = c.lit₁.1 ∨ v = c.lit₂.1 ∨ v = c.lit₃.1 := by
  simp [vars]

/-- The set `TRUE_c` of variables appearing positively in `c` (`main.tex:147`). -/
def trueVars [DecidableEq V] (c : ThreeClause V) : Finset V :=
  (if c.lit₁.2 then {c.lit₁.1} else ∅) ∪
  (if c.lit₂.2 then {c.lit₂.1} else ∅) ∪
  (if c.lit₃.2 then {c.lit₃.1} else ∅)

/-- The set `FALSE_c` of variables appearing negated in `c` (`main.tex:147`). -/
def falseVars [DecidableEq V] (c : ThreeClause V) : Finset V :=
  (if c.lit₁.2 then ∅ else {c.lit₁.1}) ∪
  (if c.lit₂.2 then ∅ else {c.lit₂.1}) ∪
  (if c.lit₃.2 then ∅ else {c.lit₃.1})

/-- Every `ThreeClause` contains exactly 3 distinct variables. -/
theorem card_vars [DecidableEq V] (c : ThreeClause V) : c.vars.card = 3 := by
  unfold vars
  rw [Finset.card_insert_of_notMem, Finset.card_pair c.ne₂₃]
  simp [c.ne₁₂, c.ne₁₃]

/-- `TRUE_c` and `FALSE_c` are disjoint. -/
theorem disjoint_trueVars_falseVars [DecidableEq V] (c : ThreeClause V) :
    Disjoint c.trueVars c.falseVars := by
  rcases c with ⟨⟨v₁, b₁⟩, ⟨v₂, b₂⟩, ⟨v₃, b₃⟩, h12, h13, h23⟩
  rw [Finset.disjoint_left]
  intro v htv hfv
  simp only [trueVars, falseVars] at htv hfv
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp_all <;> tauto

/-- `TRUE_c ∪ FALSE_c` equals `c.vars`. -/
theorem trueVars_union_falseVars [DecidableEq V] (c : ThreeClause V) :
    c.trueVars ∪ c.falseVars = c.vars := by
  rcases c with ⟨⟨v₁, b₁⟩, ⟨v₂, b₂⟩, ⟨v₃, b₃⟩, h12, h13, h23⟩
  ext v
  simp only [trueVars, falseVars, vars, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp <;> tauto

/-- Value of a single literal as a `0/1` integer: `x_i` if positive, `1 - x_i` if negated. -/
def litVal (x : V → Bool) (l : Literal V) : ℤ :=
  if l.2 then boolInt (x l.1) else 1 - boolInt (x l.1)

/-- The left-hand side of Eq. (5) (`main.tex:150`):
`∑_{x_i ∈ TRUE_c} x_i + ∑_{x_i ∈ FALSE_c} (1 - x_i)`. -/
def satSum [DecidableEq V] (c : ThreeClause V) (x : V → Bool) : ℤ :=
  (∑ v ∈ c.trueVars, boolInt (x v)) + (∑ v ∈ c.falseVars, (1 - boolInt (x v)))

/-- `satSum` equals the sum of the three literal indicators. -/
theorem satSum_eq_add [DecidableEq V] (c : ThreeClause V) (x : V → Bool) :
    c.satSum x = litVal x c.lit₁ + litVal x c.lit₂ + litVal x c.lit₃ := by
  rcases c with ⟨⟨v₁, b₁⟩, ⟨v₂, b₂⟩, ⟨v₃, b₃⟩, h12, h13, h23⟩
  unfold satSum trueVars falseVars litVal
  cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp [h12, h13, h23] <;> ring

/-- Bounds `0 ≤ c.satSum x ≤ 3`. -/
theorem satSum_bounds [DecidableEq V] (c : ThreeClause V) (x : V → Bool) :
    0 ≤ c.satSum x ∧ c.satSum x ≤ 3 := by
  rw [satSum_eq_add]
  have hb : ∀ l : Literal V, 0 ≤ litVal x l ∧ litVal x l ≤ 1 := fun l ↦ by
    unfold litVal boolInt
    cases l.2 <;> cases x l.1 <;> norm_num
  have h1 := hb c.lit₁
  have h2 := hb c.lit₂
  have h3 := hb c.lit₃
  omega

/-- A 3-SAT clause is satisfied under `x` iff `c.satSum x ≥ 1`. -/
theorem satSum_ge_one_iff [DecidableEq V] (c : ThreeClause V) (x : V → Bool) :
    1 ≤ c.satSum x ↔ c.toClause.eval x = true := by
  rw [satSum_eq_add]
  unfold toClause Clause.eval litVal boolInt
  simp only [List.any_cons, List.any_nil, Bool.or_false, Literal.eval]
  cases h1 : c.lit₁.2 <;> cases h2 : c.lit₂.2 <;> cases h3 : c.lit₃.2 <;>
    cases hx1 : x c.lit₁.1 <;> cases hx2 : x c.lit₂.1 <;> cases hx3 : x c.lit₃.1 <;> decide

/-- A 3-SAT clause is falsified under `x` iff `c.satSum x = 0`. -/
theorem satSum_eq_zero_iff [DecidableEq V] (c : ThreeClause V) (x : V → Bool) :
    c.satSum x = 0 ↔ c.toClause.eval x = false := by
  have hle := (satSum_bounds c x).1
  have hiff := satSum_ge_one_iff c x
  cases hev : c.toClause.eval x
  · rw [hev] at hiff
    have hnot : ¬ (1 ≤ c.satSum x) := fun h ↦ Bool.false_ne_true (hiff.1 h)
    constructor
    · intro _; rfl
    · intro _; omega
  · rw [hev] at hiff
    have hge : 1 ≤ c.satSum x := hiff.2 rfl
    constructor
    · intro h0; omega
    · intro hf; exact Bool.noConfusion hf

/-- The product-formulation polynomial of a 3-SAT clause (`main.tex:194`):
`∏_{x_i ∈ TRUE_c} (1 - x_i) * ∏_{x_i ∈ FALSE_c} x_i`. -/
def clauseProduct [DecidableEq V] (c : ThreeClause V) (x : V → Bool) : ℝ :=
  (∏ v ∈ c.trueVars, (1 - boolReal (x v))) * (∏ v ∈ c.falseVars, boolReal (x v))

/-- Factorized three-term expansion of `clauseProduct`. -/
theorem clauseProduct_eq_mul [DecidableEq V] (c : ThreeClause V) (x : V → Bool) :
    c.clauseProduct x =
      (if c.lit₁.2 then 1 - boolReal (x c.lit₁.1) else boolReal (x c.lit₁.1)) *
      (if c.lit₂.2 then 1 - boolReal (x c.lit₂.1) else boolReal (x c.lit₂.1)) *
      (if c.lit₃.2 then 1 - boolReal (x c.lit₃.1) else boolReal (x c.lit₃.1)) := by
  rcases c with ⟨⟨v₁, b₁⟩, ⟨v₂, b₂⟩, ⟨v₃, b₃⟩, h12, h13, h23⟩
  unfold clauseProduct trueVars falseVars
  cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp [h12, h13, h23] <;> ring

/-- On binary inputs, `clauseProduct c x` equals `0` iff clause `c` is satisfied, and `1` iff
clause `c` is falsified (`main.tex:191-195`). -/
theorem clauseProduct_eq_ite [DecidableEq V] (c : ThreeClause V) (x : V → Bool) :
    c.clauseProduct x = if c.toClause.eval x then 0 else 1 := by
  rw [clauseProduct_eq_mul]
  unfold toClause Clause.eval boolReal
  simp only [List.any_cons, List.any_nil, Bool.or_false, Literal.eval]
  cases h1 : c.lit₁.2 <;> cases h2 : c.lit₂.2 <;> cases h3 : c.lit₃.2 <;>
    cases hx1 : x c.lit₁.1 <;> cases hx2 : x c.lit₂.1 <;> cases hx3 : x c.lit₃.1 <;> norm_num

/-- The set of 2-variable monomials appearing with nonzero coefficient in the algebraic expansion
of `clauseProduct c` (`main.tex:197-231`, Table 1). A pair `{u, v} ⊂ c.vars` appears iff the
remaining third literal is positive (`true`). -/
def expansionPairs [DecidableEq V] (c : ThreeClause V) : Finset (Sym2 V) :=
  (if c.lit₁.2 then {s(c.lit₂.1, c.lit₃.1)} else ∅) ∪
  (if c.lit₂.2 then {s(c.lit₁.1, c.lit₃.1)} else ∅) ∪
  (if c.lit₃.2 then {s(c.lit₁.1, c.lit₂.1)} else ∅)

/-- A 2-variable monomial `s(u, v)` with `u ≠ v` lies in `c.expansionPairs` iff `{u, v} ⊆ c.vars`
and the unique third variable in `c.vars \ {u, v}` belongs to `c.trueVars`. -/
theorem mem_expansionPairs_iff [DecidableEq V] (c : ThreeClause V) {u v : V} (huv : u ≠ v) :
    s(u, v) ∈ c.expansionPairs ↔
      u ∈ c.vars ∧ v ∈ c.vars ∧ ∃ w ∈ c.trueVars, w ≠ u ∧ w ≠ v := by
  rcases c with ⟨⟨v₁, b₁⟩, ⟨v₂, b₂⟩, ⟨v₃, b₃⟩, h12, h13, h23⟩
  unfold expansionPairs vars trueVars
  cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_union, Finset.mem_singleton,
      Finset.notMem_empty, Finset.mem_insert, Sym2.eq_iff, or_false, false_or]
  all_goals
    constructor
    · intro h
      aesop
    · rintro ⟨hu, hv, w, hw, hwu, hwv⟩
      aesop

end ThreeClause

section LinearAndProductEquivalence

variable {V C : Type*} [Fintype C]

/-- Number of clauses satisfied by assignment `x`. -/
def numSat (I : C → ThreeClause V) (x : V → Bool) : ℕ :=
  (Finset.univ.filter fun c : C ↦ (I c).toClause.eval x = true).card

/-- Number of clauses falsified by assignment `x`. -/
def numUnsat (I : C → ThreeClause V) (x : V → Bool) : ℕ :=
  (Finset.univ.filter fun c : C ↦ (I c).toClause.eval x = false).card

/-- `numSat + numUnsat = Fintype.card C`. -/
theorem numSat_add_numUnsat (I : C → ThreeClause V) (x : V → Bool) :
    numSat I x + numUnsat I x = Fintype.card C := by
  classical
  unfold numSat numUnsat
  have hcompl : (Finset.univ.filter fun c : C ↦ (I c).toClause.eval x = false) =
      (Finset.univ.filter fun c : C ↦ (I c).toClause.eval x = true)ᶜ := by
    ext c
    simp
  rw [hcompl, Finset.card_add_card_compl]

/-- Constrained linear 3-SAT feasibility (Eq. (5), `main.tex:150`). -/
def LinearConstraintSatisfied [DecidableEq V] (I : C → ThreeClause V)
    (x : V → Bool) (z : C → Bool) : Prop :=
  ∀ c : C, boolInt (z c) ≤ (I c).satSum x

/-- **Linear formulation upper bound (Eqs. 4–6, `main.tex:148-152`)**: every feasible `z` achieves
objective `∑_c z_c ≤ numSat I x`. -/
theorem linear_obj_le_numSat [DecidableEq V] (I : C → ThreeClause V)
    (x : V → Bool) (z : C → Bool) (hfeas : LinearConstraintSatisfied I x z) :
    (∑ c : C, boolInt (z c)) ≤ (numSat I x : ℤ) := by
  have hle : ∀ c : C, boolInt (z c) ≤ if (I c).toClause.eval x = true then 1 else 0 := by
    intro c
    have hc := hfeas c
    split_ifs with hsat
    · unfold boolInt; cases z c <;> norm_num
    · have hf : (I c).toClause.eval x = false := Bool.eq_false_iff.2 hsat
      have hz0 : (I c).satSum x = 0 := (ThreeClause.satSum_eq_zero_iff (I c) x).2 hf
      rw [hz0] at hc
      cases hz : z c
      · simp [boolInt]
      · simp [boolInt, hz] at hc
  calc ∑ c : C, boolInt (z c)
      ≤ ∑ c : C, (if (I c).toClause.eval x = true then (1 : ℤ) else 0) :=
        Finset.sum_le_sum fun c _ ↦ hle c
    _ = (numSat I x : ℤ) := by
        simp [numSat, Finset.sum_boole]

/-- **Linear formulation attainability (Eqs. 4–6, `main.tex:148-152`)**: setting `z_c` to the
clause truth value satisfies Eq. (5) and achieves `∑_c z_c = numSat I x`. -/
theorem exists_linear_obj_eq_numSat [DecidableEq V] (I : C → ThreeClause V) (x : V → Bool) :
    ∃ z : C → Bool, LinearConstraintSatisfied I x z ∧
      ∑ c : C, boolInt (z c) = (numSat I x : ℤ) := by
  refine ⟨fun c ↦ (I c).toClause.eval x, ?_, ?_⟩
  · intro c
    cases h : (I c).toClause.eval x
    · simp only [boolInt, h, Bool.false_eq_true, ↓reduceIte]
      exact (ThreeClause.satSum_bounds (I c) x).1
    · simp only [boolInt, h, ↓reduceIte]
      exact (ThreeClause.satSum_ge_one_iff (I c) x).2 h
  · have hstep : ∀ c : C, boolInt ((I c).toClause.eval x) =
        if (I c).toClause.eval x = true then 1 else 0 := fun c ↦ by
      cases (I c).toClause.eval x <;> rfl
    simp_rw [hstep]
    simp [numSat, Finset.sum_boole]

/-- The paper's literal dualization residual `f_c` from `main.tex:166`:
`∑_{TRUE_c} (1 - x_i) + ∑_{FALSE_c} x_i + δ₁ + δ₂ - (2 + z_c)`. -/
def paperLinearResidual [DecidableEq V] (c : ThreeClause V) (x : V → Bool)
    (z δ₁ δ₂ : Bool) : ℤ :=
  (∑ v ∈ c.trueVars, (1 - boolInt (x v))) + (∑ v ∈ c.falseVars, boolInt (x v)) +
    boolInt δ₁ + boolInt δ₂ - (2 + boolInt z)

/-- **Formalization Note 1 (counterexample to `main.tex:166`)**: the literal contrapositive residual
`f_c = ∑_{TRUE_c}(1-x_i) + ∑_{FALSE_c} x_i + δ₁ + δ₂ - (2 + z_c)` vanishes on an unsatisfied clause
with `z = 1` (assigning zero penalty to an infeasible `z = 1`), and fails to vanish for any binary
slacks when all three literals are satisfied and `z = 1`. -/
theorem linearPenalty_paper_counterexample :
    ∃ (c : ThreeClause (Fin 3)),
      (c.toClause.eval (fun _ ↦ false) = false ∧
        paperLinearResidual c (fun _ ↦ false) true false false = 0) ∧
      (c.toClause.eval (fun _ ↦ true) = true ∧
        ∀ δ₁ δ₂ : Bool, paperLinearResidual c (fun _ ↦ true) true δ₁ δ₂ ≠ 0) := by
  let c : ThreeClause (Fin 3) :=
    ⟨(0, true), (1, true), (2, true), by decide, by decide, by decide⟩
  refine ⟨c, ⟨by decide, by decide⟩, ⟨by decide, ?_⟩⟩
  intro δ₁ δ₂
  cases δ₁ <;> cases δ₂ <;> decide

/-- **Formalization Note 1 (counterexample to `main.tex:270`)**: on clause 1 (`x₁ ∨ x₂ ∨ ¬x₃`) of
Example 1, the literal inequality `-x₁ - x₂ + x₃ - z₁ ≤ 0` permits `(x₁, x₂, x₃, z₁) = (0, 0, 1, 1)`
where the clause is falsified while `z₁ = 1`, and forbids `(0, 0, 1, 0)` where `z₁ = 0`. -/
theorem example1_line270_counterexample :
    let x₁ : ℤ := 0; let x₂ : ℤ := 0; let x₃ : ℤ := 1
    (-x₁ - x₂ + x₃ - 1 ≤ 0) ∧ ¬ (-x₁ - x₂ + x₃ - 0 ≤ 0) := by
  norm_num

/-- Sharp repaired dualization residual `f_c^{\mathrm{corr}}` obtained from the true contrapositive
`3 - S_c ≤ 3 - z_c`, i.e., `∑_{TRUE_c}(1 - x_i) + ∑_{FALSE_c} x_i + z_c + δ₁ + δ₂ - 3`: uses the
exact same variables `{x_i, z_c, δ₁, δ₂}` and hence the identical derived graph. -/
def linearResidual [DecidableEq V] (c : ThreeClause V) (x : V → Bool)
    (z δ₁ δ₂ : Bool) : ℤ :=
  (∑ v ∈ c.trueVars, (1 - boolInt (x v))) + (∑ v ∈ c.falseVars, boolInt (x v)) +
    boolInt z + boolInt δ₁ + boolInt δ₂ - 3

/-- Algebraic simplification: `linearResidual c x z δ₁ δ₂ = z + δ₁ + δ₂ - c.satSum x`. -/
theorem linearResidual_eq [DecidableEq V] (c : ThreeClause V) (x : V → Bool) (z δ₁ δ₂ : Bool) :
    linearResidual c x z δ₁ δ₂ = boolInt z + boolInt δ₁ + boolInt δ₂ - c.satSum x := by
  unfold linearResidual ThreeClause.satSum
  have h1 : (∑ v ∈ c.trueVars, (1 - boolInt (x v))) + (∑ v ∈ c.trueVars, boolInt (x v)) =
      (c.trueVars.card : ℤ) := by
    rw [← Finset.sum_add_distrib]
    simp
  have h2 : (∑ v ∈ c.falseVars, boolInt (x v)) + (∑ v ∈ c.falseVars, (1 - boolInt (x v))) =
      (c.falseVars.card : ℤ) := by
    rw [← Finset.sum_add_distrib]
    simp
  have hcard : c.trueVars.card + c.falseVars.card = 3 := by
    rw [← Finset.card_union_of_disjoint c.disjoint_trueVars_falseVars,
      c.trueVars_union_falseVars, c.card_vars]
  omega

/-- **Repaired unconstrained linear QUBO exactness (`main.tex:171-176`)**: for any penalty weight
`λ > 1`, the unconstrained quadratic objective `∑_c (z_c - λ (f_c^{\mathrm{corr}})^2)` is bounded
above by `numSat I x`, and attains `numSat I x` with zero residual on every clause. -/
theorem linear_unconstrained_le_numSat [DecidableEq V] (I : C → ThreeClause V)
    (x : V → Bool) (z δ₁ δ₂ : C → Bool) {lam : ℝ} (hlam : 1 < lam) :
    ∑ c : C, (boolReal (z c) - lam * ((linearResidual (I c) x (z c) (δ₁ c) (δ₂ c) : ℝ) ^ 2)) ≤
      (numSat I x : ℝ) := by
  have hterm : ∀ c : C,
      boolReal (z c) - lam * ((linearResidual (I c) x (z c) (δ₁ c) (δ₂ c) : ℝ) ^ 2) ≤
        if (I c).toClause.eval x = true then 1 else 0 := by
    intro c
    by_cases hres : linearResidual (I c) x (z c) (δ₁ c) (δ₂ c) = 0
    · rw [hres]
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero]
      split_ifs with hsat
      · unfold boolReal; cases z c <;> norm_num
      · have hf : (I c).toClause.eval x = false := Bool.eq_false_iff.2 hsat
        have hs0 : (I c).satSum x = 0 := (ThreeClause.satSum_eq_zero_iff (I c) x).2 hf
        rw [linearResidual_eq, hs0] at hres
        have hz0 : z c = false := by
          unfold boolInt at hres
          cases hzc : z c <;> cases hd1 : δ₁ c <;> cases hd2 : δ₂ c <;>
            simp [hzc, hd1, hd2] at hres ⊢
        simp [boolReal, hz0]
    · have hge1 : (1 : ℝ) ≤ (linearResidual (I c) x (z c) (δ₁ c) (δ₂ c) : ℝ) ^ 2 := by
        have habs : 1 ≤ |linearResidual (I c) x (z c) (δ₁ c) (δ₂ c)| :=
          Int.one_le_abs hres
        have hsq : (1 : ℤ) ≤ (linearResidual (I c) x (z c) (δ₁ c) (δ₂ c)) ^ 2 := by
          nlinarith [sq_abs (linearResidual (I c) x (z c) (δ₁ c) (δ₂ c))]
        exact_mod_cast hsq
      have hbz : boolReal (z c) ≤ 1 := by unfold boolReal; cases z c <;> norm_num
      have hneg : boolReal (z c) -
          lam * ((linearResidual (I c) x (z c) (δ₁ c) (δ₂ c) : ℝ) ^ 2) ≤ 0 := by nlinarith
      split_ifs <;> linarith
  calc ∑ c : C, (boolReal (z c) - lam * ((linearResidual (I c) x (z c) (δ₁ c) (δ₂ c) : ℝ) ^ 2))
      ≤ ∑ c : C, (if (I c).toClause.eval x = true then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun c _ ↦ hterm c
    _ = (numSat I x : ℝ) := by simp [numSat, Finset.sum_boole]

/-- Attainability of the repaired unconstrained linear QUBO optimum with zero residual on every
clause. -/
theorem exists_linear_unconstrained_eq_numSat [DecidableEq V] (I : C → ThreeClause V)
    (x : V → Bool) (lam : ℝ) :
    ∃ z δ₁ δ₂ : C → Bool,
      (∀ c : C, linearResidual (I c) x (z c) (δ₁ c) (δ₂ c) = 0) ∧
      ∑ c : C, (boolReal (z c) - lam * ((linearResidual (I c) x (z c) (δ₁ c) (δ₂ c) : ℝ) ^ 2)) =
        (numSat I x : ℝ) := by
  let z : C → Bool := fun c ↦ (I c).toClause.eval x
  let δ₁ : C → Bool := fun c ↦ decide (2 ≤ (I c).satSum x)
  let δ₂ : C → Bool := fun c ↦ decide (3 ≤ (I c).satSum x)
  have hzero : ∀ c : C, linearResidual (I c) x (z c) (δ₁ c) (δ₂ c) = 0 := by
    intro c
    rw [linearResidual_eq]
    have hb := ThreeClause.satSum_bounds (I c) x
    have hsat := ThreeClause.satSum_ge_one_iff (I c) x
    have h0 := ThreeClause.satSum_eq_zero_iff (I c) x
    by_cases hs0 : (I c).satSum x = 0
    · have hz : z c = false := h0.1 hs0
      simp [z, δ₁, δ₂, boolInt, hs0, hz]
    · have hs1 : 1 ≤ (I c).satSum x := by omega
      have hz : z c = true := hsat.1 hs1
      have hcases : (I c).satSum x = 1 ∨ (I c).satSum x = 2 ∨ (I c).satSum x = 3 := by omega
      rcases hcases with h | h | h <;> simp [z, δ₁, δ₂, boolInt, h, hz]
  refine ⟨z, δ₁, δ₂, hzero, ?_⟩
  simp only [hzero, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero]
  have hstep : ∀ c : C, boolReal (z c) = if (I c).toClause.eval x = true then 1 else 0 := fun c ↦ by
    cases h : (I c).toClause.eval x <;> simp [z, boolReal, h]
  simp_rw [hstep]
  simp [numSat, Finset.sum_boole]

/-- **Product formulation PUBO identity (`main.tex:194`)**: the sum of clause products equals the
exact number of unsatisfied clauses. -/
theorem sum_clauseProduct_eq_numUnsat [DecidableEq V] (I : C → ThreeClause V) (x : V → Bool) :
    ∑ c : C, (I c).clauseProduct x = (numUnsat I x : ℝ) := by
  simp_rw [ThreeClause.clauseProduct_eq_ite]
  have h : ∀ c : C, (if (I c).toClause.eval x = true then (0 : ℝ) else 1) =
      if (I c).toClause.eval x = false then 1 else 0 := by
    intro c; cases (I c).toClause.eval x <;> simp
  simp_rw [h]
  simp [numUnsat, Finset.sum_boole]

/-- **Product formulation PUBO equivalence (`main.tex:194`)**: the PUBO objective vanishes iff the
assignment satisfies every clause of the 3-SAT instance (equivalently `CNF.eval = true`). -/
theorem sum_clauseProduct_eq_zero_iff [DecidableEq V] (I : C → ThreeClause V) (x : V → Bool) :
    (∑ c : C, (I c).clauseProduct x = 0) ↔ ∀ c : C, (I c).toClause.eval x = true := by
  rw [sum_clauseProduct_eq_numUnsat, Nat.cast_eq_zero]
  unfold numUnsat
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- Connection to `Cslib.Logic.PL.CNF.countUnsat` on any clause enumeration `L`. -/
theorem sum_clauseProduct_list_eq_countUnsat [DecidableEq V] (L : List (ThreeClause V))
    (x : V → Bool) :
    (L.map fun c ↦ c.clauseProduct x).sum =
      (CNF.countUnsat x (L.map ThreeClause.toClause) : ℝ) := by
  induction L with
  | nil => simp [CNF.countUnsat]
  | cons c t ih =>
    rw [List.map_cons, List.sum_cons, ih, ThreeClause.clauseProduct_eq_ite]
    simp only [CNF.countUnsat, List.map_cons, List.countP_cons]
    cases c.toClause.eval x <;> simp [add_comm]

end LinearAndProductEquivalence

section LinearDerivedGraph

variable {V C : Type*}

/-- Vertices of the derived graph for the linear 3-SAT dualization (`main.tex:176-187`): original
variables `x_i`, clause indicator variables `z_c`, and two slack variables `δ_{c,1}, δ_{c,2}` per
clause. -/
inductive LinearVertex (V C : Type*) where
  | var (v : V)
  | clauseZ (c : C)
  | slack (c : C) (k : Fin 2)
  deriving DecidableEq

/-- Predicate picking out the original variable vertices `x_i`. -/
def LinearVertex.isVar : LinearVertex V C → Bool
  | .var _ => true
  | .clauseZ _ => false
  | .slack _ _ => false

instance [Fintype V] [Fintype C] : Fintype (LinearVertex V C) :=
  Fintype.ofEquiv (V ⊕ (C ⊕ C × Fin 2))
    { toFun := fun
        | .inl v => .var v
        | .inr (.inl c) => .clauseZ c
        | .inr (.inr (c, k)) => .slack c k
      invFun := fun
        | .var v => .inl v
        | .clauseZ c => .inr (.inl c)
        | .slack c k => .inr (.inr (c, k))
      left_inv := fun s ↦ by rcases s with v | c | ⟨c, k⟩ <;> rfl
      right_inv := fun w ↦ by cases w <;> rfl }

/-- The linear formulation requires exactly `3 |C|` ancillary qubits (`main.tex:176, 785`). -/
theorem card_linearAncillas [Fintype V] [Fintype C] :
    Fintype.card {w : LinearVertex V C // w.isVar = false} = 3 * Fintype.card C := by
  let e : (C ⊕ C × Fin 2) ≃ {w : LinearVertex V C // w.isVar = false} :=
    { toFun := fun
        | .inl c => ⟨.clauseZ c, rfl⟩
        | .inr (c, k) => ⟨.slack c k, rfl⟩
      invFun := fun ⟨w, hw⟩ ↦
        match w, hw with
        | .var _, hw => by simp [LinearVertex.isVar] at hw
        | .clauseZ c, _ => .inl c
        | .slack c k, _ => .inr (c, k)
      left_inv := fun s ↦ by rcases s with c | ⟨c, k⟩ <;> rfl
      right_inv := fun ⟨w, hw⟩ ↦ by
        cases w with
        | var v => simp [LinearVertex.isVar] at hw
        | clauseZ _ => rfl
        | slack _ _ => rfl }
  rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Whether vertex `w` participates in the dualized constraint of clause `c`. -/
def inLinearClause [DecidableEq V] (I : C → ThreeClause V) (c : C) : LinearVertex V C → Prop
  | .var v => v ∈ (I c).vars
  | .clauseZ c' => c' = c
  | .slack c' _ => c' = c

/-- The derived graph of the dualized linear 3-SAT formulation (`main.tex:176-187`): distinct
vertices are adjacent iff they occur together in some clause's dualized constraint (a `K₆` clique
per clause). -/
def linearDerivedGraph [DecidableEq V] (I : C → ThreeClause V) :
    SimpleGraph (LinearVertex V C) where
  Adj u w := u ≠ w ∧ ∃ c : C, inLinearClause I c u ∧ inLinearClause I c w
  symm := ⟨fun _ _ ⟨hne, c, hu, hw⟩ ↦ ⟨hne.symm, c, hw, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidability of clause incidence `inLinearClause`. -/
instance instDecidableInLinearClause [DecidableEq V] [DecidableEq C]
    (I : C → ThreeClause V) (c : C) (w : LinearVertex V C) :
    Decidable (inLinearClause I c w) := by
  cases w with
  | var v => exact inferInstanceAs (Decidable (v ∈ (I c).vars))
  | clauseZ c' => exact inferInstanceAs (Decidable (c' = c))
  | slack c' _ => exact inferInstanceAs (Decidable (c' = c))

/-- Decidability of adjacency in `linearDerivedGraph I`. -/
instance instDecidableRelLinearDerivedGraphAdj [Fintype C] [DecidableEq V] [DecidableEq C]
    (I : C → ThreeClause V) : DecidableRel (linearDerivedGraph I).Adj :=
  fun u w ↦ inferInstanceAs
    (Decidable (u ≠ w ∧ ∃ c : C, inLinearClause I c u ∧ inLinearClause I c w))

/-- Set `C_{x_i}` of clauses containing variable `x_i` (`main.tex:182`). -/
def clausesContaining [DecidableEq V] [Fintype C] (I : C → ThreeClause V) (v : V) : Finset C :=
  Finset.univ.filter fun c : C ↦ v ∈ (I c).vars

/-- Membership characterization of `clausesContaining I v`. -/
theorem mem_clausesContaining_iff [DecidableEq V] [Fintype C] {I : C → ThreeClause V}
    {v : V} {c : C} : c ∈ clausesContaining I v ↔ v ∈ (I c).vars := by
  simp [clausesContaining]

/-- Set `C_{x_i, x_j} = C_{x_i} ∩ C_{x_j}` of clauses containing both `x_i` and `x_j`
(`main.tex:186`). -/
def coClauses [DecidableEq V] [Fintype C] [DecidableEq C]
    (I : C → ThreeClause V) (u v : V) : Finset C :=
  clausesContaining I u ∩ clausesContaining I v

/-- Membership characterization of `coClauses I u v`. -/
theorem mem_coClauses_iff [DecidableEq V] [Fintype C] [DecidableEq C]
    {I : C → ThreeClause V} {u v : V} {c : C} :
    c ∈ coClauses I u v ↔ u ∈ (I c).vars ∧ v ∈ (I c).vars := by
  simp [coClauses, clausesContaining]

/-- In the linear derived graph, every clause indicator vertex `z_c` has degree `5`
(`main.tex:186`). -/
theorem linearDerivedGraph_degree_clauseZ [Fintype V] [Fintype C] [DecidableEq V]
    (I : C → ThreeClause V) [DecidableRel (linearDerivedGraph I).Adj] (c : C) :
    (linearDerivedGraph I).degree (.clauseZ c) = 5 := by
  classical
  rw [← (linearDerivedGraph I).card_neighborFinset_eq_degree (.clauseZ c)]
  let S : Finset (LinearVertex V C) :=
    ((I c).vars.image LinearVertex.var) ∪ {.slack c 0, .slack c 1}
  have hEq : (linearDerivedGraph I).neighborFinset (.clauseZ c) = S := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [linearDerivedGraph, S, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    cases w with
    | var v =>
      simp only [inLinearClause, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        LinearVertex.var.injEq, exists_eq_right, or_false]
      exact ⟨fun ⟨c', hc', hv⟩ ↦ hc' ▸ hv, fun hv ↦ ⟨c, rfl, hv⟩⟩
    | clauseZ c' =>
      simp only [inLinearClause, ne_eq, LinearVertex.clauseZ.injEq, reduceCtorEq, and_false,
        exists_false, or_self, iff_false, not_and, not_exists]
      intro hne c'' hc1 hc2
      exact hne (hc1.trans hc2.symm)
    | slack c' k =>
      simp only [inLinearClause, ne_eq, reduceCtorEq, not_false_eq_true, true_and, and_false,
        exists_false, LinearVertex.slack.injEq, false_or]
      constructor
      · rintro ⟨c'', hc1, hc2⟩
        have hce : c' = c := hc2.trans hc1.symm
        fin_cases k <;> simp [hce]
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact ⟨c, rfl, h1⟩
  rw [hEq, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ LinearVertex.var.inj h),
      (I c).card_vars, Finset.card_pair (by intro h; cases h)]
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.1 hw1 with ⟨v, _, rfl⟩
    simp at hw2

/-- In the linear derived graph, every slack vertex `δ_{c,k}` has degree `5` (`main.tex:186`). -/
theorem linearDerivedGraph_degree_slack [Fintype V] [Fintype C] [DecidableEq V]
    (I : C → ThreeClause V) [DecidableRel (linearDerivedGraph I).Adj] (c : C) (k : Fin 2) :
    (linearDerivedGraph I).degree (.slack c k) = 5 := by
  classical
  rw [← (linearDerivedGraph I).card_neighborFinset_eq_degree (.slack c k)]
  let other : Fin 2 := if k = 0 then 1 else 0
  have hk_ne : other ≠ k := by fin_cases k <;> decide
  let S : Finset (LinearVertex V C) :=
    ((I c).vars.image LinearVertex.var) ∪ {.clauseZ c, .slack c other}
  have hEq : (linearDerivedGraph I).neighborFinset (.slack c k) = S := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [linearDerivedGraph, S, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    cases w with
    | var v =>
      simp only [inLinearClause, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        LinearVertex.var.injEq, exists_eq_right, or_false]
      exact ⟨fun ⟨c', hc', hv⟩ ↦ hc' ▸ hv, fun hv ↦ ⟨c, rfl, hv⟩⟩
    | clauseZ c' =>
      simp only [inLinearClause, ne_eq, reduceCtorEq, not_false_eq_true, true_and, and_false,
        exists_false, LinearVertex.clauseZ.injEq, false_or, or_false]
      exact ⟨fun ⟨c'', hc1, hc2⟩ ↦ hc2.trans hc1.symm, fun h ↦ ⟨c, rfl, h⟩⟩
    | slack c' k' =>
      simp only [inLinearClause, ne_eq, LinearVertex.slack.injEq, reduceCtorEq, and_false,
        exists_false, false_or]
      constructor
      · rintro ⟨hne, c'', hc1, hc2⟩
        have hce : c' = c := hc2.trans hc1.symm
        refine ⟨hce, ?_⟩
        fin_cases k <;> fin_cases k' <;> simp_all [other]
      · rintro ⟨h1, h2⟩
        exact ⟨fun h ↦ hk_ne (h2.symm.trans h.2.symm), c, rfl, h1⟩
  rw [hEq, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ LinearVertex.var.inj h),
      (I c).card_vars, Finset.card_pair (by intro h; cases h)]
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.1 hw1 with ⟨v, _, rfl⟩
    simp at hw2

/-- Exact neighbor-count decomposition of `deg(x_i)` in the linear derived graph: `3 |C_{x_i}|`
ancillary neighbors plus the number of distinct co-occurring variables `x_j`. -/
theorem linearDerivedGraph_degree_var_eq_add [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (I : C → ThreeClause V) [DecidableRel (linearDerivedGraph I).Adj] (i : V) :
    (linearDerivedGraph I).degree (.var i) =
      3 * (clausesContaining I i).card +
        ((Finset.univ.erase i).filter fun j : V ↦ (coClauses I i j).Nonempty).card := by
  classical
  rw [← (linearDerivedGraph I).card_neighborFinset_eq_degree (.var i)]
  let A_z : Finset (LinearVertex V C) := (clausesContaining I i).image LinearVertex.clauseZ
  let A_0 : Finset (LinearVertex V C) := (clausesContaining I i).image (fun c ↦ .slack c 0)
  let A_1 : Finset (LinearVertex V C) := (clausesContaining I i).image (fun c ↦ .slack c 1)
  let V_co : Finset (LinearVertex V C) :=
    ((Finset.univ.erase i).filter fun j : V ↦ (coClauses I i j).Nonempty).image LinearVertex.var
  have hEq : (linearDerivedGraph I).neighborFinset (.var i) = (A_z ∪ A_0 ∪ A_1) ∪ V_co := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [linearDerivedGraph, A_z, A_0, A_1, V_co, clausesContaining, coClauses,
      Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Finset.Nonempty, Finset.mem_inter]
    cases w with
    | var j =>
      simp only [inLinearClause, ne_eq, LinearVertex.var.injEq, reduceCtorEq, and_false,
        exists_false, false_or, or_false]
      constructor
      · rintro ⟨hne, c, hi, hj⟩
        exact ⟨j, ⟨⟨⟨Ne.symm hne, trivial⟩, c, hi, hj⟩, rfl⟩⟩
      · rintro ⟨j', ⟨⟨⟨hne, _⟩, c, hi, hj⟩, rfl⟩⟩
        exact ⟨Ne.symm hne, c, hi, hj⟩
    | clauseZ c =>
      simp only [inLinearClause, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        LinearVertex.clauseZ.injEq, and_false, exists_false, or_false]
      exact ⟨fun ⟨c', hi, hc'⟩ ↦ ⟨c', hi, hc'.symm⟩, fun ⟨c', hi, hc'⟩ ↦ ⟨c', hi, hc'.symm⟩⟩
    | slack c k =>
      simp only [inLinearClause, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        LinearVertex.slack.injEq, and_false, exists_false, false_or, or_false]
      constructor
      · rintro ⟨c', hi, hc'⟩
        fin_cases k
        · left; exact ⟨c', hi, hc'.symm, rfl⟩
        · right; exact ⟨c', hi, hc'.symm, rfl⟩
      · rintro (⟨c', hi, hc', hk⟩ | ⟨c', hi, hc', hk⟩) <;> exact ⟨c', hi, hc'.symm⟩
  rw [hEq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ LinearVertex.clauseZ.inj h),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (LinearVertex.slack.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (LinearVertex.slack.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h ↦ LinearVertex.var.inj h)]
    omega
  · rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨_, _, h⟩; cases h
  · rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_image.1 h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rcases Finset.mem_image.1 h1 with ⟨_, _, h⟩; cases h
    · rcases Finset.mem_image.1 h1 with ⟨_, _, h⟩; cases h
  · rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_image.1 h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rcases Finset.mem_union.1 h1 with h1 | h1
      · rcases Finset.mem_image.1 h1 with ⟨_, _, h⟩; cases h
      · rcases Finset.mem_image.1 h1 with ⟨_, _, h⟩; cases h
    · rcases Finset.mem_image.1 h1 with ⟨_, _, h⟩; cases h

/-- Double-counting identity for co-occurring variables: `∑_{j ≠ i} |C_{x_i, x_j}| = 2 |C_{x_i}|`.
-/
theorem sum_coClauses_eq_two_mul [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (I : C → ThreeClause V) (i : V) :
    ∑ j ∈ Finset.univ.erase i, (coClauses I i j).card = 2 * (clausesContaining I i).card := by
  classical
  have hswap : ∑ j ∈ Finset.univ.erase i, (coClauses I i j).card =
      ∑ c ∈ clausesContaining I i, ((Finset.univ.erase i).filter fun j ↦ j ∈ (I c).vars).card := by
    simp only [Finset.card_eq_sum_ones, coClauses]
    trans ∑ j ∈ Finset.univ.erase i, ∑ c ∈ clausesContaining I i,
        if j ∈ (I c).vars then 1 else 0
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext c
      simp [clausesContaining]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact (Finset.sum_filter (fun j ↦ j ∈ (I c).vars) (fun _ ↦ 1)).symm
  rw [hswap]
  have heach : ∀ c ∈ clausesContaining I i,
      ((Finset.univ.erase i).filter fun j ↦ j ∈ (I c).vars).card = 2 := by
    intro c hc
    have hi : i ∈ (I c).vars := (Finset.mem_filter.1 hc).2
    have hset : ((Finset.univ.erase i).filter fun j ↦ j ∈ (I c).vars) = (I c).vars.erase i := by
      ext j; simp [and_comm]
    rw [hset, Finset.card_erase_of_mem hi, (I c).card_vars]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Repaired linear degree formula (`main.tex:184`)**: restricting the subtraction sum to
co-occurring variables `j ≠ i` with `C_{x_i, x_j} ≠ ∅` gives the exact degree of `x_i`. -/
theorem linearDerivedGraph_degree_var [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (I : C → ThreeClause V) [DecidableRel (linearDerivedGraph I).Adj] (i : V) :
    (linearDerivedGraph I).degree (.var i) =
      5 * (clausesContaining I i).card -
        ∑ j ∈ (Finset.univ.erase i).filter (fun j : V ↦ (coClauses I i j).Nonempty),
          ((coClauses I i j).card - 1) := by
  classical
  rw [linearDerivedGraph_degree_var_eq_add]
  let N := (Finset.univ.erase i).filter fun j : V ↦ (coClauses I i j).Nonempty
  have hsum_N : ∑ j ∈ N, (coClauses I i j).card = 2 * (clausesContaining I i).card := by
    rw [← sum_coClauses_eq_two_mul I i]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro j hj hnot
    have hempty : coClauses I i j = ∅ :=
      Finset.not_nonempty_iff_eq_empty.1 fun hne ↦ hnot (Finset.mem_filter.2 ⟨hj, hne⟩)
    simp [hempty]
  have hsplit : ∑ j ∈ N, ((coClauses I i j).card - 1) + N.card =
      ∑ j ∈ N, (coClauses I i j).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hpos : 1 ≤ (coClauses I i j).card :=
      Finset.card_pos.2 (Finset.mem_filter.1 hj).2
    omega
  dsimp only [N] at hsum_N hsplit
  omega

/-- **Linear degree bounds (`main.tex:186`)**: `3 |C_{x_i}| ≤ deg(x_i) ≤ 5 |C_{x_i}|`. -/
theorem linearDerivedGraph_degree_var_bounds [Fintype V] [Fintype C] [DecidableEq V]
    (I : C → ThreeClause V) [DecidableRel (linearDerivedGraph I).Adj] (i : V) :
    3 * (clausesContaining I i).card ≤ (linearDerivedGraph I).degree (.var i) ∧
      (linearDerivedGraph I).degree (.var i) ≤ 5 * (clausesContaining I i).card := by
  classical
  constructor
  · rw [linearDerivedGraph_degree_var_eq_add]; omega
  · rw [linearDerivedGraph_degree_var]; exact Nat.sub_le _ _

/-- **Maximum degree of the linear derived graph (`main.tex:186`)**: whenever `C` is nonempty,
the maximum degree is achieved at an original variable vertex `x_i` and is at least `5`. -/
theorem linearDerivedGraph_maxDegree [Fintype V] [Fintype C] [DecidableEq V]
    [Nonempty C] (I : C → ThreeClause V) [DecidableRel (linearDerivedGraph I).Adj] :
    (linearDerivedGraph I).maxDegree =
      Finset.univ.sup (fun i : V ↦ (linearDerivedGraph I).degree (.var i)) := by
  classical
  have h5_le : 5 ≤ Finset.univ.sup (fun i : V ↦ (linearDerivedGraph I).degree (.var i)) := by
    obtain ⟨c₀⟩ := ‹Nonempty C›
    let i₀ : V := (I c₀).lit₁.1
    have hmem : c₀ ∈ clausesContaining I i₀ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ c₀, by simp [i₀, ThreeClause.vars]⟩
    have h1 : 1 ≤ (clausesContaining I i₀).card := Finset.card_pos.2 ⟨c₀, hmem⟩
    let j₂ : V := (I c₀).lit₂.1
    let j₃ : V := (I c₀).lit₃.1
    have h2 : 2 ≤ ((Finset.univ.erase i₀).filter fun j : V ↦ (coClauses I i₀ j).Nonempty).card := by
      have hj₂ : j₂ ∈ (Finset.univ.erase i₀).filter fun j : V ↦ (coClauses I i₀ j).Nonempty := by
        refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨(I c₀).ne₁₂.symm, Finset.mem_univ _⟩,
          ⟨c₀, Finset.mem_inter.2 ⟨hmem, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩⟩⟩
        simp [j₂, ThreeClause.vars]
      have hj₃ : j₃ ∈ (Finset.univ.erase i₀).filter fun j : V ↦ (coClauses I i₀ j).Nonempty := by
        refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨(I c₀).ne₁₃.symm, Finset.mem_univ _⟩,
          ⟨c₀, Finset.mem_inter.2 ⟨hmem, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩⟩⟩
        simp [j₃, ThreeClause.vars]
      have hsub : ({j₂, j₃} : Finset V) ⊆
          (Finset.univ.erase i₀).filter fun j : V ↦ (coClauses I i₀ j).Nonempty := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      calc 2 = ({j₂, j₃} : Finset V).card := (Finset.card_pair (I c₀).ne₂₃).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hd5 : 5 ≤ (linearDerivedGraph I).degree (.var i₀) := by
      rw [linearDerivedGraph_degree_var_eq_add]; omega
    exact hd5.trans (Finset.le_sup (f := fun i : V ↦ (linearDerivedGraph I).degree (.var i))
      (Finset.mem_univ i₀))
  apply le_antisymm
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun w ↦ ?_
    cases w with
    | var i =>
      exact Finset.le_sup (f := fun i : V ↦ (linearDerivedGraph I).degree (.var i))
        (Finset.mem_univ i)
    | clauseZ c => rw [linearDerivedGraph_degree_clauseZ I c]; exact h5_le
    | slack c k => rw [linearDerivedGraph_degree_slack I c k]; exact h5_le
  · refine Finset.sup_le fun i _ ↦ (linearDerivedGraph I).degree_le_maxDegree (.var i)

/-- **Formalization Note 2 (counterexample to unrestricted sum in `main.tex:184`)**: on Example 1's
variable `x₃` (which never co-occurs with `x₅`), the unrestricted integer formula
`5 |C_{x₃}| - ∑_{j ≠ 3} (|C_{x₃, x_j}| - 1)` evaluates to `10`, whereas the actual degree of `x₃`
in `linearDerivedGraph` is `9`. -/
theorem linearDegree_paper_sum_counterexample :
    ∃ (I : Fin 4 → ThreeClause (Fin 5)),
      (5 * (clausesContaining I 2).card : ℤ) -
          ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase 2, ((coClauses I 2 j).card - 1 : ℤ) = 10 ∧
      ∃ (_ : DecidableRel (linearDerivedGraph I).Adj),
        (linearDerivedGraph I).degree (.var 2) = 9 := by
  classical
  let c0 : ThreeClause (Fin 5) :=
    ⟨(0, true), (1, true), (2, false), by decide, by decide, by decide⟩
  let c1 : ThreeClause (Fin 5) :=
    ⟨(0, true), (2, true), (3, true), by decide, by decide, by decide⟩
  let c2 : ThreeClause (Fin 5) :=
    ⟨(1, false), (3, true), (4, true), by decide, by decide, by decide⟩
  let c3 : ThreeClause (Fin 5) :=
    ⟨(0, true), (1, false), (4, true), by decide, by decide, by decide⟩
  let I : Fin 4 → ThreeClause (Fin 5) := ![c0, c1, c2, c3]
  refine ⟨I, ?_, inferInstance, ?_⟩
  · have hc2 : (clausesContaining I 2).card = 2 := by decide
    have hco0 : (coClauses I 2 0).card = 2 := by decide
    have hco1 : (coClauses I 2 1).card = 1 := by decide
    have hco3 : (coClauses I 2 3).card = 1 := by decide
    have hco4 : (coClauses I 2 4).card = 0 := by decide
    have her : (Finset.univ : Finset (Fin 5)).erase 2 = {0, 1, 3, 4} := by decide
    rw [hc2, her]
    simp [hco0, hco1, hco3, hco4]
  · rw [linearDerivedGraph_degree_var_eq_add]
    have h1 : (clausesContaining I 2).card = 2 := by decide
    have h2 : (((Finset.univ : Finset (Fin 5)).erase 2).filter
        fun j : Fin 5 ↦ (coClauses I 2 j).Nonempty).card = 3 := by decide
    rw [h1, h2]

end LinearDerivedGraph

section ProductHypergraphAndTable1

variable {V C : Type*}

/-- The derived 3-uniform hypergraph for the product formulation of a 3-SAT instance
(`main.tex:292`, Fig. 2). -/
def productDerivedHypergraph [DecidableEq V] (I : C → ThreeClause V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e : Set V | ∃ c : C, ((I c).vars : Set V) = e}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Hyperedge membership characterization for `productDerivedHypergraph I`. -/
theorem mem_productDerivedHypergraph_edgeSet_iff [DecidableEq V] {I : C → ThreeClause V}
    {e : Set V} :
    e ∈ E(productDerivedHypergraph I) ↔ ∃ c : C, ((I c).vars : Set V) = e := by
  rfl

/-- Number of unsubstituted 2-variable monomials incident to vertex `v` in clause `c` when pair
`s(b, c_var)` is substituted (`main.tex:199-232`, Table 1). -/
def table1Deg [DecidableEq V] (cl : ThreeClause V) (v : V) : ℕ :=
  ((cl.expansionPairs.erase s(cl.lit₂.1, cl.lit₃.1)).filter fun e ↦ v ∈ e).card

/-- **Table 1 (`tab:3SATdegrees`, `main.tex:214-225`)**: exact polynomial expansions and
unsubstituted 2-variable degree contributions `(deg(x_a), deg(x_b), deg(x_c))` under substitution
`u_{b,c} = x_b x_c` for all 6 canonical sign patterns. -/
theorem table1_expansions (xa xb xc : ℝ) :
    ((1 - xa) * (1 - xb) * (1 - xc) =
        1 - xa - xb - xc + xa * xc + xb * xc + xa * xb - xa * xb * xc) ∧
    (xa * (1 - xb) * (1 - xc) = xa - xa * xb - xa * xc + xa * xb * xc) ∧
    ((1 - xa) * xb * (1 - xc) = xb - xa * xb - xb * xc + xa * xb * xc) ∧
    (xa * xb * (1 - xc) = xa * xb - xa * xb * xc) ∧
    ((1 - xa) * xb * xc = xb * xc - xa * xb * xc) ∧
    (xa * xb * xc = xa * xb * xc) := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, rfl⟩

/-- **Table 1 (`tab:3SATdegrees`, `main.tex:214-225`)**: exact degree-contribution triples
`(deg(x_a), deg(x_b), deg(x_c))` for all 6 rows of Table 1. -/
theorem table1_degrees :
    let mkC (pa pb pc : Bool) : ThreeClause (Fin 3) :=
      ⟨(0, pa), (1, pb), (2, pc), (by decide : (0 : Fin 3) ≠ 1),
        (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2)⟩
    let row (pa pb pc : Bool) : ℕ × ℕ × ℕ :=
      (table1Deg (mkC pa pb pc) 0, table1Deg (mkC pa pb pc) 1, table1Deg (mkC pa pb pc) 2)
    row true true true = (2, 1, 1) ∧
    row false true true = (2, 1, 1) ∧
    row true false true = (1, 1, 0) ∧
    row false false true = (1, 1, 0) ∧
    row true false false = (0, 0, 0) ∧
    row false false false = (0, 0, 0) := by
  decide

end ProductHypergraphAndTable1

end Papers.arxiv_2108_03281
