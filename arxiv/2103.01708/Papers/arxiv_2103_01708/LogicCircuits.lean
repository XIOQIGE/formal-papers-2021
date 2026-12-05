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

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.CarrySave
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Papers.arxiv_2103_01708.Compiler
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Logical Gates, Logical Constraints, Adders, and Multi-bit Binary Multiplier QUBO

This module formalizes Section 8 (Eqs. 17–20, Codeblocks 8–9, and Figs. 2–5) of
M. Zaman, K. Tanahashi, and S. Tanaka, *"PyQUBO: Python Library for Mapping Combinatorial
Optimization Problems to QUBO Form"* (`arXiv:2103.01708`).

## Main definitions

* `Papers.arxiv_2103_01708.notGatePoly`, `andGatePoly`, `orGatePoly`, `xorGatePoly`:
  analytical multilinear polynomial representations of `NOT`, `AND`, `OR`, and `XOR`
  (`main.tex:686-691`).
* `Papers.arxiv_2103_01708.notConstEnergy`, `andConstEnergy`, `orConstEnergy`,
  `xorConstEnergy`: quadratic QUBO constraint Hamiltonians (`NotConst`, `AndConst`,
  `OrConst`, `XorConst`; `main.tex:702-717`).
* `Papers.arxiv_2103_01708.halfAdderEnergy`, `fullAdderEnergy`: half-adder
  (`XorConst + AndConst`, Codeblock 9) and full-adder (two half-adders + `OrConst`,
  `main.tex:775-782`) constraint Hamiltonians.
* `Papers.arxiv_2103_01708.kBitAdderEnergy`, `kBitAdderTopZeroEnergy`,
  `multiplierQuboEnergy`: general `(j + 1)`-by-`(k + 1)`-bit binary array multiplier QUBO
  with exact gate counts `j' * k'` AND gates and `(j' - 1) * k'` adders (`main.tex:722, 784`).

## Main results

* `notGatePoly_eq`, `andGatePoly_eq`, `orGatePoly_eq`, `xorGatePoly_eq`,
  `gatePoly_matches_cslib_interpretation`: exact agreement with Boolean truth tables and
  upstream `Cslib.Circuits.Boolean.interpretation`.
* `notConstEnergy_eq_zero_iff`, `andConstEnergy_eq_zero_iff`, `orConstEnergy_eq_zero_iff`,
  `exists_xorConstEnergy_eq_zero_iff`: nonnegativity, exact zero-energy characterization,
  and unit violation gap for all four logical constraints.
* `no_auxiliary_free_quadratic_xor_penalty`: impossibility of representing `XorConst` as a
  nonnegative 3-variable quadratic polynomial without an auxiliary variable.
* `exists_halfAdderEnergy_eq_zero_iff_arith`, `codeblock9_halfAdder_rows`,
  `exists_fullAdderEnergy_eq_zero_iff_arith`: arithmetic correctness of half-adder and
  full-adder QUBOs (reusing `Cslib.Circuits.Boolean.maj3` and
  `Cslib.Circuits.Boolean.toNat_xor_add_two_mul_toNat_maj3`).
* `exists_multiplierQuboEnergy_eq_zero_iff`, `integer_factoring_via_multiplier_qubo`,
  `threeBit_multiplier_gate_counts`, `threeBit_factoring_twelve_witness`: soundness and
  completeness of the `(j + 1)`-by-`(k + 1)`-bit binary multiplier QUBO for multiplication
  and integer factoring (using `Cslib.BitString.equivFin`).
-/

public section

namespace Papers.arxiv_2103_01708

open Cslib
open Cslib.BitString
open Cslib.Circuits.Boolean

/-! ### Section 8.1: Analytical Representations of Logical Gates -/

/-- Analytical polynomial representation `NOT(a) = 1 - a` (`main.tex:687`). -/
def notGatePoly (a : Bool) : ℝ :=
  1 - bitVal ℝ a

/-- Analytical polynomial representation `AND(a, b) = a b` (`main.tex:688`). -/
def andGatePoly (a b : Bool) : ℝ :=
  bitVal ℝ a * bitVal ℝ b

/-- Analytical polynomial representation `OR(a, b) = a + b - a b` (`main.tex:689`). -/
def orGatePoly (a b : Bool) : ℝ :=
  bitVal ℝ a + bitVal ℝ b - bitVal ℝ a * bitVal ℝ b

/-- Analytical polynomial representation `XOR(a, b) = a + b - 2 a b` (`main.tex:690`). -/
def xorGatePoly (a b : Bool) : ℝ :=
  bitVal ℝ a + bitVal ℝ b - 2 * (bitVal ℝ a * bitVal ℝ b)

/-- `NOT(a) = 1 - a` matches Boolean negation (`Cslib.BitString.bitVal_not`). -/
theorem notGatePoly_eq (a : Bool) : notGatePoly a = bitVal ℝ (!a) :=
  (bitVal_not a).symm

/-- `AND(a, b) = a b` matches Boolean conjunction. -/
theorem andGatePoly_eq (a b : Bool) : andGatePoly a b = bitVal ℝ (a && b) := by
  cases a <;> cases b <;> norm_num [andGatePoly, bitVal_false, bitVal_true]

/-- `OR(a, b) = a + b - a b` matches Boolean disjunction. -/
theorem orGatePoly_eq (a b : Bool) : orGatePoly a b = bitVal ℝ (a || b) := by
  cases a <;> cases b <;> norm_num [orGatePoly, bitVal_false, bitVal_true]

/-- `XOR(a, b) = a + b - 2 a b` matches Boolean exclusive-or. -/
theorem xorGatePoly_eq (a b : Bool) : xorGatePoly a b = bitVal ℝ (a ^^ b) := by
  cases a <;> cases b <;> norm_num [xorGatePoly, bitVal_false, bitVal_true]

/-- The analytical gate polynomials agree with the upstream Boolean circuit gate semantics
`Cslib.Circuits.Boolean.interpretation` on `Op.not`, `Op.and`, and `Op.or`. -/
theorem gatePoly_matches_cslib_interpretation (a b : Bool) :
    notGatePoly a = bitVal ℝ (interpretation Op.not (fun _ ↦ a)) ∧
      andGatePoly a b = bitVal ℝ (interpretation Op.and (fun i ↦ if i = 0 then a else b)) ∧
      orGatePoly a b = bitVal ℝ (interpretation Op.or (fun i ↦ if i = 0 then a else b)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [notGatePoly_eq]; rfl
  · rw [andGatePoly_eq]; rfl
  · rw [orGatePoly_eq]; rfl

/-- All four analytical gate representations lie in `Cslib.BitString.lowDegree ℝ (Fin 2) 2`. -/
theorem gatePolys_mem_lowDegree :
    (fun x : Fin 2 → Bool ↦ notGatePoly (x 0)) ∈ lowDegree ℝ (Fin 2) 2 ∧
      (fun x : Fin 2 → Bool ↦ andGatePoly (x 0) (x 1)) ∈ lowDegree ℝ (Fin 2) 2 ∧
      (fun x : Fin 2 → Bool ↦ orGatePoly (x 0) (x 1)) ∈ lowDegree ℝ (Fin 2) 2 ∧
      (fun x : Fin 2 → Bool ↦ xorGatePoly (x 0) (x 1)) ∈ lowDegree ℝ (Fin 2) 2 := by
  have h0 : (fun x : Fin 2 → Bool ↦ bitVal ℝ (x 0)) ∈ lowDegree ℝ (Fin 2) 2 := by
    simpa [monomial_singleton] using
      monomial_mem_lowDegree (R := ℝ) (S := ({0} : Finset (Fin 2))) (D := 2) (by decide)
  have h1 : (fun x : Fin 2 → Bool ↦ bitVal ℝ (x 1)) ∈ lowDegree ℝ (Fin 2) 2 := by
    simpa [monomial_singleton] using
      monomial_mem_lowDegree (R := ℝ) (S := ({1} : Finset (Fin 2))) (D := 2) (by decide)
  have hmul : (fun x : Fin 2 → Bool ↦ bitVal ℝ (x 0) * bitVal ℝ (x 1)) ∈
      lowDegree ℝ (Fin 2) 2 := by
    have hmon := monomial_mem_lowDegree (R := ℝ) (S := ({0, 1} : Finset (Fin 2))) (D := 2)
      (by decide)
    have heq : monomial ℝ ({0, 1} : Finset (Fin 2)) =
        fun x ↦ bitVal ℝ (x 0) * bitVal ℝ (x 1) := by
      ext x
      have hu : ({0, 1} : Finset (Fin 2)) = {0} ∪ {1} := by decide
      rw [hu]
      have hm := congrFun (monomial_mul (R := ℝ) ({0} : Finset (Fin 2)) {1}) x
      simpa [Pi.mul_apply, monomial_singleton] using hm.symm
    rwa [heq] at hmon
  have heq_not : (fun x : Fin 2 → Bool ↦ notGatePoly (x 0)) =
      1 - (fun x : Fin 2 → Bool ↦ bitVal ℝ (x 0)) := by
    ext x; simp [notGatePoly]
  have heq_or : (fun x : Fin 2 → Bool ↦ orGatePoly (x 0) (x 1)) =
      ((fun x ↦ bitVal ℝ (x 0)) + (fun x ↦ bitVal ℝ (x 1))) -
        (fun x ↦ bitVal ℝ (x 0) * bitVal ℝ (x 1)) := by
    ext x; simp [orGatePoly]
  have heq_xor : (fun x : Fin 2 → Bool ↦ xorGatePoly (x 0) (x 1)) =
      ((fun x ↦ bitVal ℝ (x 0)) + (fun x ↦ bitVal ℝ (x 1))) -
        (2 : ℝ) • (fun x ↦ bitVal ℝ (x 0) * bitVal ℝ (x 1)) := by
    ext x; simp [xorGatePoly]
  refine ⟨?_, hmul, ?_, ?_⟩
  · rw [heq_not]; exact one_sub_mem_lowDegree h0
  · rw [heq_or]; exact Submodule.sub_mem _ (Submodule.add_mem _ h0 h1) hmul
  · rw [heq_xor]
    exact Submodule.sub_mem _ (Submodule.add_mem _ h0 h1) (Submodule.smul_mem _ (2 : ℝ) hmul)

/-! ### Section 8.2: Logical Constraints (`NotConst`, `AndConst`, `OrConst`, `XorConst`) -/

/-- Quadratic penalty for `NotConst(a, b)`: `(a + b - 1)^2`, vanishing iff `b = !a`. -/
def notConstEnergy (a b : Bool) : ℝ :=
  (bitVal ℝ a + bitVal ℝ b - 1) ^ 2

/-- Quadratic penalty for `AndConst(a, b, c)`: Rosenberg penalty `ab - 2c(a + b) + 3c`. -/
def andConstEnergy (a b c : Bool) : ℝ :=
  andPenalty c a b

/-- Quadratic penalty for `OrConst(a, b, c)`: `a + b + c + ab - 2c(a + b)`
(Codeblock 8, `main.tex:707-716`). -/
def orConstEnergy (a b c : Bool) : ℝ :=
  bitVal ℝ a + bitVal ℝ b + bitVal ℝ c + bitVal ℝ a * bitVal ℝ b -
    2 * bitVal ℝ c * (bitVal ℝ a + bitVal ℝ b)

/-- Quadratic penalty for `XorConst(a, b, c)` with one auxiliary carry variable `d`:
`(a + b - c - 2d)^2`. -/
def xorConstEnergy (a b c d : Bool) : ℝ :=
  (bitVal ℝ a + bitVal ℝ b - bitVal ℝ c - 2 * bitVal ℝ d) ^ 2

/-- `notConstEnergy` is nonnegative. -/
theorem notConstEnergy_nonneg (a b : Bool) : 0 ≤ notConstEnergy a b :=
  sq_nonneg _

/-- `notConstEnergy` vanishes iff `b = !a`. -/
theorem notConstEnergy_eq_zero_iff (a b : Bool) :
    notConstEnergy a b = 0 ↔ b = !a := by
  cases a <;> cases b <;> norm_num [notConstEnergy, bitVal_false, bitVal_true]

/-- `notConstEnergy` equals `1` whenever `b ≠ !a`. -/
theorem notConstEnergy_eq_one_of_ne {a b : Bool} (h : b ≠ !a) :
    notConstEnergy a b = 1 := by
  cases a <;> cases b <;> simp_all [notConstEnergy, bitVal_false, bitVal_true]

/-- `andConstEnergy` is nonnegative. -/
theorem andConstEnergy_nonneg (a b c : Bool) : 0 ≤ andConstEnergy a b c :=
  andPenalty_nonneg c a b

/-- `andConstEnergy` vanishes iff `c = (a && b)`. -/
theorem andConstEnergy_eq_zero_iff (a b c : Bool) :
    andConstEnergy a b c = 0 ↔ c = (a && b) :=
  andPenalty_eq_zero_iff c a b

/-- `andConstEnergy` is at least `1` whenever `c ≠ (a && b)`. -/
theorem one_le_andConstEnergy_of_ne {a b c : Bool} (h : c ≠ (a && b)) :
    1 ≤ andConstEnergy a b c :=
  one_le_andPenalty_of_ne h

/-- `orConstEnergy` is nonnegative. -/
theorem orConstEnergy_nonneg (a b c : Bool) : 0 ≤ orConstEnergy a b c := by
  cases a <;> cases b <;> cases c <;> norm_num [orConstEnergy, bitVal_false, bitVal_true]

/-- `orConstEnergy` vanishes iff `c = (a || b)`. -/
theorem orConstEnergy_eq_zero_iff (a b c : Bool) :
    orConstEnergy a b c = 0 ↔ c = (a || b) := by
  cases a <;> cases b <;> cases c <;> norm_num [orConstEnergy, bitVal_false, bitVal_true]

/-- `orConstEnergy` is at least `1` whenever `c ≠ (a || b)`. -/
theorem one_le_orConstEnergy_of_ne {a b c : Bool} (h : c ≠ (a || b)) :
    1 ≤ orConstEnergy a b c := by
  cases a <;> cases b <;> cases c <;>
    simp_all [orConstEnergy, bitVal_false, bitVal_true]

/-- Verification of Codeblock 8 (`main.tex:709-716`): `OrConst(1, 0, 1)` has energy `0.0`
and `OrConst(0, 1, 0)` has energy `1.0`. -/
theorem codeblock8_orConst_example :
    orConstEnergy true false true = 0 ∧ orConstEnergy false true false = 1 := by
  norm_num [orConstEnergy, bitVal_false, bitVal_true]

/-- `xorConstEnergy` is nonnegative. -/
theorem xorConstEnergy_nonneg (a b c d : Bool) : 0 ≤ xorConstEnergy a b c d :=
  sq_nonneg _

/-- `xorConstEnergy` vanishes iff `c = (a ^^ b)` and `d = (a && b)`. -/
theorem xorConstEnergy_eq_zero_iff (a b c d : Bool) :
    xorConstEnergy a b c d = 0 ↔ c = (a ^^ b) ∧ d = (a && b) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [xorConstEnergy, bitVal_false, bitVal_true]

/-- Existential zero-energy characterization of `XorConst`:
`(∃ d, xorConstEnergy a b c d = 0) ↔ c = (a ^^ b)`. -/
theorem exists_xorConstEnergy_eq_zero_iff (a b c : Bool) :
    (∃ d : Bool, xorConstEnergy a b c d = 0) ↔ c = (a ^^ b) := by
  constructor
  · rintro ⟨d, hd⟩
    exact ((xorConstEnergy_eq_zero_iff a b c d).1 hd).1
  · intro hc
    exact ⟨a && b, (xorConstEnergy_eq_zero_iff a b c (a && b)).2 ⟨hc, rfl⟩⟩

/-- Every violating assignment `c ≠ (a ^^ b)` incurs energy at least `1` for every `d`. -/
theorem one_le_xorConstEnergy_of_ne {a b c : Bool} (h : c ≠ (a ^^ b)) (d : Bool) :
    1 ≤ xorConstEnergy a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [xorConstEnergy, bitVal_false, bitVal_true] <;> norm_num

/-- Impossibility of an auxiliary-free quadratic `XOR` penalty: no 3-variable quadratic
polynomial `Q(a, b, c)` vanishes on all valid `XOR` triples (`c = a ^^ b`) while staying
strictly positive on all invalid `XOR` triples (`c ≠ a ^^ b`). Hence at least one auxiliary
variable (such as `d` in `xorConstEnergy`) is mathematically necessary. -/
theorem no_auxiliary_free_quadratic_xor_penalty :
    ¬ ∃ (k₀ ka kb kc kab kac kbc : ℝ),
      let Q : Bool → Bool → Bool → ℝ := fun a b c ↦
        k₀ + ka * bitVal ℝ a + kb * bitVal ℝ b + kc * bitVal ℝ c +
          kab * bitVal ℝ a * bitVal ℝ b + kac * bitVal ℝ a * bitVal ℝ c +
          kbc * bitVal ℝ b * bitVal ℝ c
      (∀ a b c : Bool, c = (a ^^ b) → Q a b c = 0) ∧
      (∀ a b c : Bool, c ≠ (a ^^ b) → 0 < Q a b c) := by
  rintro ⟨k₀, ka, kb, kc, kab, kac, kbc, hzero, hpos⟩
  have h000 := hzero false false false rfl
  have h110 := hzero true true false rfl
  have h101 := hzero true false true rfl
  have h011 := hzero false true true rfl
  have h100 := hpos true false false (by decide)
  have h010 := hpos false true false (by decide)
  have h001 := hpos false false true (by decide)
  have h111 := hpos true true true (by decide)
  simp only [bitVal_false, bitVal_true] at h000 h110 h101 h011 h100 h010 h001 h111
  linarith

/-! ### Section 8.2.1: Half-Adder and Full-Adder Constraint Hamiltonians -/

/-- Half-adder constraint Hamiltonian `XorConst(a, b, s) + AndConst(a, b, c)`
(Codeblock 9, `main.tex:746-751`). -/
def halfAdderEnergy (a b s c d : Bool) : ℝ :=
  xorConstEnergy a b s d + andConstEnergy a b c

/-- `halfAdderEnergy` is nonnegative. -/
theorem halfAdderEnergy_nonneg (a b s c d : Bool) : 0 ≤ halfAdderEnergy a b s c d :=
  add_nonneg (xorConstEnergy_nonneg a b s d) (andConstEnergy_nonneg a b c)

/-- Exact zero-energy characterization of the half-adder QUBO (`main.tex:746-773`):
`∃ d, halfAdderEnergy a b s c d = 0` iff `s = a ^^ b` and `c = a && b`. -/
theorem exists_halfAdderEnergy_eq_zero_iff (a b s c : Bool) :
    (∃ d : Bool, halfAdderEnergy a b s c d = 0) ↔ s = (a ^^ b) ∧ c = (a && b) := by
  constructor
  · rintro ⟨d, hd⟩
    unfold halfAdderEnergy at hd
    have hx := xorConstEnergy_nonneg a b s d
    have ha := andConstEnergy_nonneg a b c
    have hx0 : xorConstEnergy a b s d = 0 := by linarith
    have ha0 : andConstEnergy a b c = 0 := by linarith
    exact ⟨((xorConstEnergy_eq_zero_iff a b s d).1 hx0).1,
      (andConstEnergy_eq_zero_iff a b c).1 ha0⟩
  · rintro ⟨hs, hc⟩
    refine ⟨a && b, ?_⟩
    unfold halfAdderEnergy
    rw [(xorConstEnergy_eq_zero_iff a b s (a && b)).2 ⟨hs, rfl⟩,
      (andConstEnergy_eq_zero_iff a b c).2 hc, add_zero]

/-- Arithmetic half-adder characterization: zero energy iff `a + b = s + 2c`. -/
theorem exists_halfAdderEnergy_eq_zero_iff_arith (a b s c : Bool) :
    (∃ d : Bool, halfAdderEnergy a b s c d = 0) ↔
      a.toNat + b.toNat = s.toNat + 2 * c.toNat := by
  rw [exists_halfAdderEnergy_eq_zero_iff]
  cases a <;> cases b <;> cases s <;> cases c <;> decide

/-- Verification of the six output rows printed in Codeblock 9 (`main.tex:763-768`):
the four valid half-adder rows have minimum energy `0`, while `(0, 1, 1, 1)` and
`(1, 1, 1, 1)` have minimum energy `1`. -/
theorem codeblock9_halfAdder_rows :
    (∃ d, halfAdderEnergy false false false false d = 0) ∧
      (∃ d, halfAdderEnergy false true true false d = 0) ∧
      (∃ d, halfAdderEnergy true false true false d = 0) ∧
      (∃ d, halfAdderEnergy true true false true d = 0) ∧
      ((∀ d, 1 ≤ halfAdderEnergy false true true true d) ∧
        halfAdderEnergy false true true true false = 1) ∧
      ((∀ d, 1 ≤ halfAdderEnergy true true true true d) ∧
        halfAdderEnergy true true true true true = 1) := by
  refine ⟨⟨false, ?_⟩, ⟨false, ?_⟩, ⟨false, ?_⟩, ⟨true, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [halfAdderEnergy, xorConstEnergy, andConstEnergy, andPenalty_val, bitVal_false]
  · simp [halfAdderEnergy, xorConstEnergy, andConstEnergy, andPenalty_val,
      bitVal_false, bitVal_true]
  · simp [halfAdderEnergy, xorConstEnergy, andConstEnergy, andPenalty_val,
      bitVal_false, bitVal_true]
  · norm_num [halfAdderEnergy, xorConstEnergy, andConstEnergy, andPenalty_val,
      bitVal_false, bitVal_true]
  · intro d
    cases d <;> norm_num [halfAdderEnergy, xorConstEnergy, andConstEnergy, andPenalty_val,
      bitVal_false, bitVal_true]
  · norm_num [halfAdderEnergy, xorConstEnergy, andConstEnergy, andPenalty_val,
      bitVal_false, bitVal_true]
  · intro d
    cases d <;> norm_num [halfAdderEnergy, xorConstEnergy, andConstEnergy, andPenalty_val,
      bitVal_false, bitVal_true]
  · norm_num [halfAdderEnergy, xorConstEnergy, andConstEnergy, andPenalty_val,
      bitVal_false, bitVal_true]

/-- Full-adder constraint Hamiltonian constructed from two half-adders and one `OR` gate
(Fig. 5 & `main.tex:775-782`): `HA(a, b; s1, c1) + HA(s1, cin; s, c2) + OrConst(c1, c2, cout)`. -/
def fullAdderEnergy (a b cin s cout s1 c1 c2 d1 d2 : Bool) : ℝ :=
  halfAdderEnergy a b s1 c1 d1 +
    halfAdderEnergy s1 cin s c2 d2 +
    orConstEnergy c1 c2 cout

/-- `fullAdderEnergy` is nonnegative. -/
theorem fullAdderEnergy_nonneg (a b cin s cout s1 c1 c2 d1 d2 : Bool) :
    0 ≤ fullAdderEnergy a b cin s cout s1 c1 c2 d1 d2 :=
  add_nonneg
    (add_nonneg (halfAdderEnergy_nonneg a b s1 c1 d1) (halfAdderEnergy_nonneg s1 cin s c2 d2))
    (orConstEnergy_nonneg c1 c2 cout)

/-- Exact zero-energy characterization of the full-adder QUBO (`main.tex:775-782`) in terms
of `XOR` and upstream `Cslib.Circuits.Boolean.maj3`. -/
theorem exists_fullAdderEnergy_eq_zero_iff (a b cin s cout : Bool) :
    (∃ s1 c1 c2 d1 d2 : Bool, fullAdderEnergy a b cin s cout s1 c1 c2 d1 d2 = 0) ↔
      s = ((a ^^ b) ^^ cin) ∧ cout = maj3 a b cin := by
  constructor
  · rintro ⟨s1, c1, c2, d1, d2, h0⟩
    unfold fullAdderEnergy at h0
    have hha1 := halfAdderEnergy_nonneg a b s1 c1 d1
    have hha2 := halfAdderEnergy_nonneg s1 cin s c2 d2
    have hor := orConstEnergy_nonneg c1 c2 cout
    have h1 : halfAdderEnergy a b s1 c1 d1 = 0 := by linarith
    have h2 : halfAdderEnergy s1 cin s c2 d2 = 0 := by linarith
    have h3 : orConstEnergy c1 c2 cout = 0 := by linarith
    obtain ⟨hs1, hc1⟩ := (exists_halfAdderEnergy_eq_zero_iff a b s1 c1).1 ⟨d1, h1⟩
    obtain ⟨hs, hc2⟩ := (exists_halfAdderEnergy_eq_zero_iff s1 cin s c2).1 ⟨d2, h2⟩
    have hcout := (orConstEnergy_eq_zero_iff c1 c2 cout).1 h3
    subst hs1 hc1 hc2 hs hcout
    cases a <;> cases b <;> cases cin <;> decide
  · rintro ⟨hs, hcout⟩
    refine ⟨a ^^ b, a && b, (a ^^ b) && cin, a && b, (a ^^ b) && cin, ?_⟩
    unfold fullAdderEnergy
    have h1 : halfAdderEnergy a b (a ^^ b) (a && b) (a && b) = 0 := by
      unfold halfAdderEnergy
      rw [(xorConstEnergy_eq_zero_iff _ _ _ _).2 ⟨rfl, rfl⟩,
        (andConstEnergy_eq_zero_iff _ _ _).2 rfl, add_zero]
    have h2 : halfAdderEnergy (a ^^ b) cin s ((a ^^ b) && cin) ((a ^^ b) && cin) = 0 := by
      unfold halfAdderEnergy
      rw [(xorConstEnergy_eq_zero_iff _ _ _ _).2 ⟨hs, rfl⟩,
        (andConstEnergy_eq_zero_iff _ _ _).2 rfl, add_zero]
    have hmaj : ((a && b) || ((a ^^ b) && cin)) = maj3 a b cin := by
      cases a <;> cases b <;> cases cin <;> decide
    have h3 : orConstEnergy (a && b) ((a ^^ b) && cin) cout = 0 :=
      (orConstEnergy_eq_zero_iff _ _ _).2 (hcout.trans hmaj.symm)
    linarith

private lemma bool_eq_of_toNat_eq {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Arithmetic full-adder characterization (`main.tex:775-782`), reusing upstream
`Cslib.Circuits.Boolean.toNat_xor_add_two_mul_toNat_maj3`: zero energy iff
`a + b + cin = s + 2 * cout`. -/
theorem exists_fullAdderEnergy_eq_zero_iff_arith (a b cin s cout : Bool) :
    (∃ s1 c1 c2 d1 d2 : Bool, fullAdderEnergy a b cin s cout s1 c1 c2 d1 d2 = 0) ↔
      a.toNat + b.toNat + cin.toNat = s.toNat + 2 * cout.toNat := by
  rw [exists_fullAdderEnergy_eq_zero_iff]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact (toNat_xor_add_two_mul_toNat_maj3 a b cin).symm
  · intro harith
    have hspec := toNat_xor_add_two_mul_toNat_maj3 a b cin
    have hs_eq : s.toNat = ((a ^^ b) ^^ cin).toNat := by
      have hs_lt : s.toNat < 2 := by cases s <;> decide
      have hx_lt : ((a ^^ b) ^^ cin).toNat < 2 := by cases (a ^^ b) ^^ cin <;> decide
      omega
    have hc_eq : cout.toNat = (maj3 a b cin).toNat := by omega
    exact ⟨bool_eq_of_toNat_eq hs_eq, bool_eq_of_toNat_eq hc_eq⟩

/-! ### Section 8.2.1: Multi-bit Binary Array Multiplier QUBO and Integer Factoring -/

/-- Auxiliary carry helper: internal carry `car i` for `i < k`, or final carry-out `cout`
at the top bit `i = k`. -/
private def adderCarryOut {k : ℕ} (car : Fin k → Bool) (cout : Bool) (i : Fin (k + 1)) : Bool :=
  if h : i.1 < k then car ⟨i.1, h⟩ else cout

/-- `(k + 1)`-bit ripple-carry adder constraint Hamiltonian built from `1` half-adder (bit `0`)
and `k` full-adders (bits `1, ..., k`). -/
def kBitAdderEnergy (k : ℕ) (x y s : BitString (k + 1)) (cout : Bool)
    (car : Fin k → Bool) (aux : Fin (k + 1) → Fin 5 → Bool) : ℝ :=
  halfAdderEnergy (x 0) (y 0) (s 0) (adderCarryOut car cout 0) (aux 0 0) +
    ∑ i : Fin k,
      fullAdderEnergy (x i.succ) (y i.succ) (car i) (s i.succ)
        (adderCarryOut car cout i.succ)
        (aux i.succ 0) (aux i.succ 1) (aux i.succ 2) (aux i.succ 3) (aux i.succ 4)

/-- `(k + 1)`-bit ripple-carry adder when the MSB `x (Fin.last k)` is `false` (used in row 1
of the binary multiplier, `main.tex:784`), replacing the top full-adder by a second half-adder
when `k ≥ 1` (giving `2` half-adders and `k - 1` full-adders). -/
def kBitAdderTopZeroEnergy (k : ℕ) (x y s : BitString (k + 1)) (cout : Bool)
    (car : Fin k → Bool) (aux : Fin (k + 1) → Fin 5 → Bool) : ℝ :=
  match k with
  | 0 => halfAdderEnergy (x 0) (y 0) (s 0) cout (aux 0 0)
  | m + 1 =>
    halfAdderEnergy (x 0) (y 0) (s 0) (car 0) (aux 0 0) +
      (∑ i : Fin m,
        fullAdderEnergy (x i.castSucc.succ) (y i.castSucc.succ) (car i.castSucc)
          (s i.castSucc.succ) (car i.succ)
          (aux i.castSucc.succ 0) (aux i.castSucc.succ 1) (aux i.castSucc.succ 2)
          (aux i.castSucc.succ 3) (aux i.castSucc.succ 4)) +
      halfAdderEnergy (y (Fin.last (m + 1))) (car (Fin.last m))
        (s (Fin.last (m + 1))) cout (aux (Fin.last (m + 1)) 0)

/-- Nonnegativity of `kBitAdderEnergy`. -/
theorem kBitAdderEnergy_nonneg (k : ℕ) (x y s : BitString (k + 1)) (cout : Bool)
    (car : Fin k → Bool) (aux : Fin (k + 1) → Fin 5 → Bool) :
    0 ≤ kBitAdderEnergy k x y s cout car aux := by
  unfold kBitAdderEnergy
  exact add_nonneg (halfAdderEnergy_nonneg _ _ _ _ _)
    (Finset.sum_nonneg fun i _ ↦ fullAdderEnergy_nonneg _ _ _ _ _ _ _ _ _ _)

/-- Nonnegativity of `kBitAdderTopZeroEnergy`. -/
theorem kBitAdderTopZeroEnergy_nonneg (k : ℕ) (x y s : BitString (k + 1)) (cout : Bool)
    (car : Fin k → Bool) (aux : Fin (k + 1) → Fin 5 → Bool) :
    0 ≤ kBitAdderTopZeroEnergy k x y s cout car aux := by
  cases k with
  | zero => exact halfAdderEnergy_nonneg _ _ _ _ _
  | succ m =>
    unfold kBitAdderTopZeroEnergy
    exact add_nonneg
      (add_nonneg (halfAdderEnergy_nonneg _ _ _ _ _)
        (Finset.sum_nonneg fun i _ ↦ fullAdderEnergy_nonneg _ _ _ _ _ _ _ _ _ _))
      (halfAdderEnergy_nonneg _ _ _ _ _)

/-- General bitwise-to-arithmetic identity for an `n`-bit ripple-carry chain. -/
private lemma ripple_arith_of_bitwise :
    ∀ (n : ℕ) (x y s : BitString n) (car : BitString (n + 1)),
      (∀ i : Fin n, (x i).toNat + (y i).toNat + (car i.castSucc).toNat =
        (s i).toNat + 2 * (car i.succ).toNat) →
      (BitString.equivFin n x : ℕ) + (BitString.equivFin n y : ℕ) + (car 0).toNat =
        (BitString.equivFin n s : ℕ) + 2 ^ n * (car (Fin.last n)).toNat
  | 0, x, y, s, car, _ => by
    simp
  | n + 1, x, y, s, car, h => by
    have ih := ripple_arith_of_bitwise n (Fin.init x) (Fin.init y) (Fin.init s) (Fin.init car)
      (fun i ↦ by
        have hi := h i.castSucc
        simpa [Fin.init, Fin.castSucc_succ] using hi)
    have hlast := h (Fin.last n)
    have hx := BitString.val_equivFin_succ x
    have hy := BitString.val_equivFin_succ y
    have hs := BitString.val_equivFin_succ s
    have hcar0 : Fin.init car 0 = car 0 := rfl
    have hcarlast : Fin.init car (Fin.last n) = car (Fin.last n).castSucc := rfl
    have hcarsucc : car (Fin.last n).succ = car (Fin.last (n + 1)) := by
      congr 1
    rw [hcar0, hcarlast] at ih
    rw [hcarsucc] at hlast
    have hlast_mul :
        2 ^ n * ((x (Fin.last n)).toNat + (y (Fin.last n)).toNat +
          (car (Fin.last n).castSucc).toNat) =
        2 ^ n * ((s (Fin.last n)).toNat + 2 * (car (Fin.last (n + 1))).toNat) :=
      congrArg (2 ^ n * ·) hlast
    rw [hx, hy, hs, pow_succ]
    linarith

/-- Recursive ripple-carry bitstring addition producing sum bits and carry chain. -/
private def rippleAddBits :
    ∀ (n : ℕ), BitString n → BitString n → Bool → BitString n × BitString (n + 1)
  | 0, _, _, cin => (Fin.elim0, fun _ ↦ cin)
  | n + 1, x, y, cin =>
    let (sInit, cInit) := rippleAddBits n (Fin.init x) (Fin.init y) cin
    let cIn := cInit (Fin.last n)
    let sLast := (x (Fin.last n) ^^ y (Fin.last n)) ^^ cIn
    let cOut := maj3 (x (Fin.last n)) (y (Fin.last n)) cIn
    (Fin.snoc (α := fun _ ↦ Bool) sInit sLast, Fin.snoc (α := fun _ ↦ Bool) cInit cOut)

private lemma rippleAddBits_spec :
    ∀ (n : ℕ) (x y : BitString n) (cin : Bool),
      let res := rippleAddBits n x y cin
      res.2 0 = cin ∧
      ∀ i : Fin n,
        (x i).toNat + (y i).toNat + (res.2 i.castSucc).toNat =
          (res.1 i).toNat + 2 * (res.2 i.succ).toNat
  | 0, _, _, _ => ⟨rfl, fun i ↦ Fin.elim0 i⟩
  | n + 1, x, y, cin => by
    have ih := rippleAddBits_spec n (Fin.init x) (Fin.init y) cin
    set res := rippleAddBits n (Fin.init x) (Fin.init y) cin
    let sLast : Bool := (x (Fin.last n) ^^ y (Fin.last n)) ^^ res.2 (Fin.last n)
    let cOut : Bool := maj3 (x (Fin.last n)) (y (Fin.last n)) (res.2 (Fin.last n))
    have hres_eq : rippleAddBits (n + 1) x y cin =
        (Fin.snoc (α := fun _ ↦ Bool) res.1 sLast, Fin.snoc (α := fun _ ↦ Bool) res.2 cOut) := rfl
    rw [hres_eq]
    constructor
    · dsimp only
      have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
      exact ih.1
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · have hsucc : (Fin.last n).succ = Fin.last (n + 1) := by apply Fin.ext; simp
        simp only [Fin.snoc_castSucc, Fin.snoc_last, hsucc]
        exact (toNat_xor_add_two_mul_toNat_maj3 _ _ _).symm
      · intro j
        have hj := ih.2 j
        have hsc : j.castSucc.succ = j.succ.castSucc := rfl
        simp only [hsc, Fin.snoc_castSucc]
        exact hj

/-- Exact arithmetic soundness and completeness of the `(k + 1)`-bit ripple-carry adder QUBO. -/
theorem exists_kBitAdderEnergy_eq_zero_iff (k : ℕ) (x y s : BitString (k + 1)) (cout : Bool) :
    (∃ (car : Fin k → Bool) (aux : Fin (k + 1) → Fin 5 → Bool),
      kBitAdderEnergy k x y s cout car aux = 0) ↔
    (BitString.equivFin (k + 1) x : ℕ) + (BitString.equivFin (k + 1) y : ℕ) =
      (BitString.equivFin (k + 1) s : ℕ) + 2 ^ (k + 1) * cout.toNat := by
  constructor
  · rintro ⟨car, aux, h0⟩
    unfold kBitAdderEnergy at h0
    have hha_nn := halfAdderEnergy_nonneg (x 0) (y 0) (s 0) (adderCarryOut car cout 0) (aux 0 0)
    have hsum_nn : 0 ≤ ∑ i : Fin k,
        fullAdderEnergy (x i.succ) (y i.succ) (car i) (s i.succ)
          (adderCarryOut car cout i.succ)
          (aux i.succ 0) (aux i.succ 1) (aux i.succ 2) (aux i.succ 3) (aux i.succ 4) :=
      Finset.sum_nonneg fun i _ ↦ fullAdderEnergy_nonneg _ _ _ _ _ _ _ _ _ _
    have hha0 : halfAdderEnergy (x 0) (y 0) (s 0) (adderCarryOut car cout 0) (aux 0 0) = 0 := by
      linarith
    have hfa0 : ∀ i : Fin k,
        fullAdderEnergy (x i.succ) (y i.succ) (car i) (s i.succ)
          (adderCarryOut car cout i.succ)
          (aux i.succ 0) (aux i.succ 1) (aux i.succ 2) (aux i.succ 3) (aux i.succ 4) = 0 := by
      intro i
      have hsum0 : ∑ j : Fin k,
          fullAdderEnergy (x j.succ) (y j.succ) (car j) (s j.succ)
            (adderCarryOut car cout j.succ)
            (aux j.succ 0) (aux j.succ 1) (aux j.succ 2) (aux j.succ 3) (aux j.succ 4) = 0 := by
        linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ fullAdderEnergy_nonneg _ _ _ _ _ _ _ _ _ _)).1 hsum0 i (Finset.mem_univ i)
    let cFull : BitString (k + 2) := Fin.cons false (adderCarryOut car cout)
    have hbit : ∀ i : Fin (k + 1),
        (x i).toNat + (y i).toNat + (cFull i.castSucc).toNat =
          (s i).toNat + 2 * (cFull i.succ).toNat := by
      intro i
      refine Fin.cases ?_ ?_ i
      · have h0a := (exists_halfAdderEnergy_eq_zero_iff_arith _ _ _ _).1 ⟨aux 0 0, hha0⟩
        simp only [cFull, Fin.castSucc_zero, Fin.cons_zero, Bool.toNat_false, add_zero,
          Fin.cons_succ]
        exact h0a
      · intro j
        have hfa := (exists_fullAdderEnergy_eq_zero_iff_arith _ _ _ _ _).1
          ⟨aux j.succ 0, aux j.succ 1, aux j.succ 2, aux j.succ 3, aux j.succ 4, hfa0 j⟩
        have hcin : cFull j.succ.castSucc = car j := by
          have h1 : j.succ.castSucc = j.castSucc.succ := rfl
          rw [h1]
          simp [cFull, adderCarryOut, j.2]
        have hcout_j : cFull j.succ.succ = adderCarryOut car cout j.succ := rfl
        rw [hcin, hcout_j]
        exact hfa
    have harith := ripple_arith_of_bitwise (k + 1) x y s cFull hbit
    have hc0 : cFull 0 = false := rfl
    have hclast : cFull (Fin.last (k + 1)) = cout := by
      have h1 : Fin.last (k + 1) = (Fin.last k).succ := by apply Fin.ext; simp
      rw [h1]
      simp [cFull, adderCarryOut]
    rw [hc0, hclast] at harith
    simpa using harith
  · intro harith
    set res := rippleAddBits (k + 1) x y false
    have hspec := rippleAddBits_spec (k + 1) x y false
    have hres_arith := ripple_arith_of_bitwise (k + 1) x y res.1 res.2 hspec.2
    rw [hspec.1, Bool.toNat_false, add_zero] at hres_arith
    have hs_lt : (BitString.equivFin (k + 1) s : ℕ) < 2 ^ (k + 1) :=
      (BitString.equivFin (k + 1) s).2
    have hr_lt : (BitString.equivFin (k + 1) res.1 : ℕ) < 2 ^ (k + 1) :=
      (BitString.equivFin (k + 1) res.1).2
    have hcout_eq : cout = res.2 (Fin.last (k + 1)) := by
      apply bool_eq_of_toNat_eq
      have h2pow : 0 < 2 ^ (k + 1) := by positivity
      have hmul : (BitString.equivFin (k + 1) s : ℕ) + 2 ^ (k + 1) * cout.toNat =
          (BitString.equivFin (k + 1) res.1 : ℕ) +
            2 ^ (k + 1) * (res.2 (Fin.last (k + 1))).toNat := by omega
      have hdiv := congrArg (· / 2 ^ (k + 1)) hmul
      rw [Nat.add_mul_div_left _ _ h2pow, Nat.add_mul_div_left _ _ h2pow,
        Nat.div_eq_of_lt hs_lt, Nat.div_eq_of_lt hr_lt, zero_add, zero_add] at hdiv
      exact hdiv
    have hs_eq : s = res.1 := by
      apply (BitString.equivFin (k + 1)).injective
      apply Fin.ext
      rw [hcout_eq] at harith
      omega
    subst hs_eq hcout_eq
    let car : Fin k → Bool := fun i ↦ res.2 i.castSucc.succ
    have hco : ∀ i : Fin (k + 1),
        adderCarryOut car (res.2 (Fin.last (k + 1))) i = res.2 i.succ := by
      intro i
      unfold adderCarryOut
      by_cases hi : i.1 < k
      · simp only [hi, ↓reduceDIte, car]
        congr 1
      · simp only [hi, ↓reduceDIte]
        have heq : i.succ = Fin.last (k + 1) := by apply Fin.ext; dsimp; omega
        rw [heq]
    have h0_ex : ∃ d,
        halfAdderEnergy (x 0) (y 0) (res.1 0)
          (adderCarryOut car (res.2 (Fin.last (k + 1))) 0) d = 0 := by
      rw [exists_halfAdderEnergy_eq_zero_iff_arith, hco 0]
      have h0 := hspec.2 0
      rw [Fin.castSucc_zero, hspec.1, Bool.toNat_false, add_zero] at h0
      exact h0
    have hfa_ex : ∀ i : Fin k, ∃ s1 c1 c2 d1 d2,
        fullAdderEnergy (x i.succ) (y i.succ) (car i) (res.1 i.succ)
          (adderCarryOut car (res.2 (Fin.last (k + 1))) i.succ) s1 c1 c2 d1 d2 = 0 := fun i ↦ by
      rw [exists_fullAdderEnergy_eq_zero_iff_arith, hco i.succ]
      exact hspec.2 i.succ
    obtain ⟨d0, hd0⟩ := h0_ex
    choose s1 c1 c2 d1 d2 hfa using hfa_ex
    let aux : Fin (k + 1) → Fin 5 → Bool := fun i ↦
      Fin.cases (fun _ ↦ d0)
        (fun j idx ↦ match idx with
          | 0 => s1 j | 1 => c1 j | 2 => c2 j | 3 => d1 j | 4 => d2 j) i
    refine ⟨car, aux, ?_⟩
    unfold kBitAdderEnergy
    have hsum0 : ∑ i : Fin k,
        fullAdderEnergy (x i.succ) (y i.succ) (car i) (res.1 i.succ)
          (adderCarryOut car _ i.succ)
          (aux i.succ 0) (aux i.succ 1) (aux i.succ 2) (aux i.succ 3) (aux i.succ 4) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hfa i
    rw [hsum0, add_zero]
    exact hd0

/-- Arithmetic soundness and completeness of `kBitAdderTopZeroEnergy` when `x (Fin.last k) = false`
(row 1 of the binary multiplier, `main.tex:784`). -/
theorem exists_kBitAdderTopZeroEnergy_eq_zero_iff (k : ℕ) (x y s : BitString (k + 1))
    (hxtop : k = 0 ∨ x (Fin.last k) = false) (cout : Bool) :
    (∃ (car : Fin k → Bool) (aux : Fin (k + 1) → Fin 5 → Bool),
      kBitAdderTopZeroEnergy k x y s cout car aux = 0) ↔
    (BitString.equivFin (k + 1) x : ℕ) + (BitString.equivFin (k + 1) y : ℕ) =
      (BitString.equivFin (k + 1) s : ℕ) + 2 ^ (k + 1) * cout.toNat := by
  cases k with
  | zero =>
    have h := exists_kBitAdderEnergy_eq_zero_iff 0 x y s cout
    simpa [kBitAdderEnergy, kBitAdderTopZeroEnergy, adderCarryOut] using h
  | succ m =>
    have htop : x (Fin.last (m + 1)) = false := hxtop.resolve_left (Nat.succ_ne_zero m)
    rw [← exists_kBitAdderEnergy_eq_zero_iff (m + 1) x y s cout]
    constructor
    · rintro ⟨car, aux, h0⟩
      unfold kBitAdderTopZeroEnergy at h0
      have hha1_nn := halfAdderEnergy_nonneg (x 0) (y 0) (s 0) (car 0) (aux 0 0)
      have hmid_nn : 0 ≤ ∑ i : Fin m,
          fullAdderEnergy (x i.castSucc.succ) (y i.castSucc.succ) (car i.castSucc)
            (s i.castSucc.succ) (car i.succ)
            (aux i.castSucc.succ 0) (aux i.castSucc.succ 1) (aux i.castSucc.succ 2)
            (aux i.castSucc.succ 3) (aux i.castSucc.succ 4) :=
        Finset.sum_nonneg fun i _ ↦ fullAdderEnergy_nonneg _ _ _ _ _ _ _ _ _ _
      have hha2_nn := halfAdderEnergy_nonneg (y (Fin.last (m + 1))) (car (Fin.last m))
        (s (Fin.last (m + 1))) cout (aux (Fin.last (m + 1)) 0)
      have hha1 : halfAdderEnergy (x 0) (y 0) (s 0) (car 0) (aux 0 0) = 0 := by linarith
      have hmid : ∑ i : Fin m,
          fullAdderEnergy (x i.castSucc.succ) (y i.castSucc.succ) (car i.castSucc)
            (s i.castSucc.succ) (car i.succ)
            (aux i.castSucc.succ 0) (aux i.castSucc.succ 1) (aux i.castSucc.succ 2)
            (aux i.castSucc.succ 3) (aux i.castSucc.succ 4) = 0 := by linarith
      have hha2 : halfAdderEnergy (y (Fin.last (m + 1))) (car (Fin.last m))
          (s (Fin.last (m + 1))) cout (aux (Fin.last (m + 1)) 0) = 0 := by linarith
      have htop_arith := (exists_halfAdderEnergy_eq_zero_iff_arith _ _ _ _).1
        ⟨aux (Fin.last (m + 1)) 0, hha2⟩
      have hfa_last_ex : ∃ s1 c1 c2 d1 d2,
          fullAdderEnergy (x (Fin.last (m + 1))) (y (Fin.last (m + 1))) (car (Fin.last m))
            (s (Fin.last (m + 1))) cout s1 c1 c2 d1 d2 = 0 := by
        rw [exists_fullAdderEnergy_eq_zero_iff_arith, htop, Bool.toNat_false, zero_add]
        exact htop_arith
      obtain ⟨s1, c1, c2, d1, d2, hfa_last⟩ := hfa_last_ex
      let aux' : Fin (m + 2) → Fin 5 → Bool := fun i idx ↦
        if i = Fin.last (m + 1) then
          match idx with | 0 => s1 | 1 => c1 | 2 => c2 | 3 => d1 | 4 => d2
        else aux i idx
      refine ⟨car, aux', ?_⟩
      unfold kBitAdderEnergy
      rw [Fin.sum_univ_castSucc]
      have h0_ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
        intro h; have := congrArg Fin.val h; simp at this
      have hco0 : adderCarryOut car cout 0 = car 0 := by simp [adderCarryOut]
      have hha1' : halfAdderEnergy (x 0) (y 0) (s 0) (adderCarryOut car cout 0) (aux' 0 0) = 0 := by
        simp only [aux', h0_ne, ↓reduceIte, hco0]
        exact hha1
      have hmid' : ∑ i : Fin m,
          fullAdderEnergy (x i.castSucc.succ) (y i.castSucc.succ) (car i.castSucc)
            (s i.castSucc.succ) (adderCarryOut car cout i.castSucc.succ)
            (aux' i.castSucc.succ 0) (aux' i.castSucc.succ 1) (aux' i.castSucc.succ 2)
            (aux' i.castSucc.succ 3) (aux' i.castSucc.succ 4) = 0 := by
        rw [← hmid]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : i.castSucc.succ ≠ Fin.last (m + 1) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hcoi : adderCarryOut car cout i.castSucc.succ = car i.succ := by
          simp only [adderCarryOut, Fin.val_succ, Fin.val_castSucc, Nat.succ_lt_succ_iff, i.2,
            ↓reduceDIte]
          rfl
        simp [aux', hne, hcoi]
      have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := by apply Fin.ext; simp
      have hco_last : adderCarryOut car cout (Fin.last m).succ = cout := by
        simp [adderCarryOut]
      have hlast' :
          fullAdderEnergy (x (Fin.last m).succ) (y (Fin.last m).succ) (car (Fin.last m))
            (s (Fin.last m).succ) (adderCarryOut car cout (Fin.last m).succ)
            (aux' (Fin.last m).succ 0) (aux' (Fin.last m).succ 1) (aux' (Fin.last m).succ 2)
            (aux' (Fin.last m).succ 3) (aux' (Fin.last m).succ 4) = 0 := by
        rw [hco_last, hlast_eq]
        simpa [aux'] using hfa_last
      linarith
    · rintro ⟨car, aux, h0⟩
      unfold kBitAdderEnergy at h0
      rw [Fin.sum_univ_castSucc] at h0
      have hha1_nn := halfAdderEnergy_nonneg (x 0) (y 0) (s 0) (adderCarryOut car cout 0) (aux 0 0)
      have hmid_nn : 0 ≤ ∑ i : Fin m,
          fullAdderEnergy (x i.castSucc.succ) (y i.castSucc.succ) (car i.castSucc)
            (s i.castSucc.succ) (adderCarryOut car cout i.castSucc.succ)
            (aux i.castSucc.succ 0) (aux i.castSucc.succ 1) (aux i.castSucc.succ 2)
            (aux i.castSucc.succ 3) (aux i.castSucc.succ 4) :=
        Finset.sum_nonneg fun i _ ↦ fullAdderEnergy_nonneg _ _ _ _ _ _ _ _ _ _
      have hlast_nn := fullAdderEnergy_nonneg (x (Fin.last m).succ) (y (Fin.last m).succ)
        (car (Fin.last m)) (s (Fin.last m).succ) (adderCarryOut car cout (Fin.last m).succ)
        (aux (Fin.last m).succ 0) (aux (Fin.last m).succ 1) (aux (Fin.last m).succ 2)
        (aux (Fin.last m).succ 3) (aux (Fin.last m).succ 4)
      have hha1 : halfAdderEnergy (x 0) (y 0) (s 0) (adderCarryOut car cout 0) (aux 0 0) = 0 := by
        linarith
      have hmid : ∑ i : Fin m,
          fullAdderEnergy (x i.castSucc.succ) (y i.castSucc.succ) (car i.castSucc)
            (s i.castSucc.succ) (adderCarryOut car cout i.castSucc.succ)
            (aux i.castSucc.succ 0) (aux i.castSucc.succ 1) (aux i.castSucc.succ 2)
            (aux i.castSucc.succ 3) (aux i.castSucc.succ 4) = 0 := by linarith
      have hlast : fullAdderEnergy (x (Fin.last m).succ) (y (Fin.last m).succ)
          (car (Fin.last m)) (s (Fin.last m).succ) (adderCarryOut car cout (Fin.last m).succ)
          (aux (Fin.last m).succ 0) (aux (Fin.last m).succ 1) (aux (Fin.last m).succ 2)
          (aux (Fin.last m).succ 3) (aux (Fin.last m).succ 4) = 0 := by linarith
      have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := by apply Fin.ext; simp
      have hco_last : adderCarryOut car cout (Fin.last m).succ = cout := by simp [adderCarryOut]
      rw [hco_last, hlast_eq] at hlast
      have htop_arith := (exists_fullAdderEnergy_eq_zero_iff_arith _ _ _ _ _).1
        ⟨_, _, _, _, _, hlast⟩
      rw [htop, Bool.toNat_false, zero_add] at htop_arith
      obtain ⟨dtop, hdtop⟩ := (exists_halfAdderEnergy_eq_zero_iff_arith _ _ _ _).2 htop_arith
      let aux' : Fin (m + 2) → Fin 5 → Bool := fun i idx ↦
        if i = Fin.last (m + 1) then dtop else aux i idx
      refine ⟨car, aux', ?_⟩
      unfold kBitAdderTopZeroEnergy
      have h0_ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
        intro h; have := congrArg Fin.val h; simp at this
      have hco0 : adderCarryOut car cout 0 = car 0 := by simp [adderCarryOut]
      rw [hco0] at hha1
      have hha1' : halfAdderEnergy (x 0) (y 0) (s 0) (car 0) (aux' 0 0) = 0 := by
        simpa [aux', h0_ne] using hha1
      have hmid' : ∑ i : Fin m,
          fullAdderEnergy (x i.castSucc.succ) (y i.castSucc.succ) (car i.castSucc)
            (s i.castSucc.succ) (car i.succ)
            (aux' i.castSucc.succ 0) (aux' i.castSucc.succ 1) (aux' i.castSucc.succ 2)
            (aux' i.castSucc.succ 3) (aux' i.castSucc.succ 4) = 0 := by
        rw [← hmid]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : i.castSucc.succ ≠ Fin.last (m + 1) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hcoi : adderCarryOut car cout i.castSucc.succ = car i.succ := by
          simp only [adderCarryOut, Fin.val_succ, Fin.val_castSucc, Nat.succ_lt_succ_iff, i.2,
            ↓reduceDIte]
          rfl
        simp [aux', hne, hcoi]
      have hha2' : halfAdderEnergy (y (Fin.last (m + 1))) (car (Fin.last m))
          (s (Fin.last (m + 1))) cout (aux' (Fin.last (m + 1)) 0) = 0 := by
        simpa [aux'] using hdtop
      linarith

/-- Shift a `(k + 1)`-bit running sum right by 1 bit and insert carry `c` at the MSB. -/
private def shiftRow {k : ℕ} (u : BitString (k + 1)) (c : Bool) : BitString (k + 1) :=
  fun i ↦ if h : i.1 < k then u ⟨i.1 + 1, Nat.succ_lt_succ h⟩ else c

private lemma val_shiftRow {k : ℕ} (u : BitString (k + 1)) (c : Bool) :
    (BitString.equivFin (k + 1) u : ℕ) + 2 ^ (k + 1) * c.toNat =
      (u 0).toNat + 2 * (BitString.equivFin (k + 1) (shiftRow u c) : ℕ) := by
  rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : (0 : Fin (k + 1)).1 = 0 := rfl
  simp only [h0, pow_zero, mul_one, shiftRow, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
    Fin.val_last, lt_irrefl]
  have hsum : 2 * ∑ i : Fin k, (u ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).toNat * 2 ^ i.1 =
      ∑ i : Fin k, (u i.succ).toNat * 2 ^ i.succ.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (k + 1)) = i.succ := rfl
    rw [hidx]
    simp only [Fin.val_succ, pow_succ]
    ring
  rw [mul_add, hsum, pow_succ]
  ring

/-- Auxiliary wire assignment for the `(j + 1)`-by-`(k + 1)`-bit binary array multiplier QUBO. -/
@[ext]
structure MultiplierAux (j k : ℕ) where
  /-- Partial product bits `m r c = b r && a c` (`(j + 1) * (k + 1)` AND outputs). -/
  partProd : Fin (j + 1) → BitString (k + 1)
  /-- Running row sums `u r` after accumulating rows `0, ..., r` (`u 0 = partProd 0`). -/
  rowSum : Fin (j + 1) → BitString (k + 1)
  /-- Row carry-out bits `cRow r` (`cRow 0 = false`). -/
  rowCarry : Fin (j + 1) → Bool
  /-- Internal ripple-adder carries for each of the `j` adder rows. -/
  adderCarry : Fin j → Fin k → Bool
  /-- Internal XOR/half-adder/full-adder auxiliary wires for each adder cell. -/
  adderAux : Fin j → Fin (k + 1) → Fin 5 → Bool

/-- Equality penalty `(x - y)^2` tying two wired signals together in QUBO form. -/
def wireEqEnergy (x y : Bool) : ℝ :=
  (bitVal ℝ x - bitVal ℝ y) ^ 2

private lemma wireEqEnergy_nonneg (x y : Bool) : 0 ≤ wireEqEnergy x y :=
  sq_nonneg _

private lemma wireEqEnergy_eq_zero_iff (x y : Bool) : wireEqEnergy x y = 0 ↔ x = y := by
  cases x <;> cases y <;> norm_num [wireEqEnergy, bitVal_false, bitVal_true]

/-- General `(j + 1)`-by-`(k + 1)`-bit binary array multiplier QUBO Hamiltonian
(`main.tex:722-724, 784`), composed of `(j + 1) * (k + 1)` `AndConst` constraints and
`j * (k + 1)` adders (using the row-1 `kBitAdderTopZeroEnergy` optimization with `2`
half-adders when `k ≥ 1`, yielding `9` ANDs, `3` half-adders, and `3` full-adders for `3 × 3`),
plus wire-equality penalties binding the product bits `p : BitString ((j + 1) + (k + 1))`. -/
def multiplierQuboEnergy (j k : ℕ) (a : BitString (k + 1)) (b : BitString (j + 1))
    (p : BitString ((j + 1) + (k + 1))) (w : MultiplierAux j k) : ℝ :=
  (∑ r : Fin (j + 1), ∑ c : Fin (k + 1), andConstEnergy (b r) (a c) (w.partProd r c)) +
    (∑ c : Fin (k + 1), wireEqEnergy (w.rowSum 0 c) (w.partProd 0 c)) +
    wireEqEnergy (w.rowCarry 0) false +
    (∑ r : Fin j,
      if r.1 = 0 then
        kBitAdderTopZeroEnergy k (shiftRow (w.rowSum r.castSucc) (w.rowCarry r.castSucc))
          (w.partProd r.succ) (w.rowSum r.succ) (w.rowCarry r.succ)
          (w.adderCarry r) (w.adderAux r)
      else
        kBitAdderEnergy k (shiftRow (w.rowSum r.castSucc) (w.rowCarry r.castSucc))
          (w.partProd r.succ) (w.rowSum r.succ) (w.rowCarry r.succ)
          (w.adderCarry r) (w.adderAux r)) +
    (∑ r : Fin j, wireEqEnergy (p ⟨r.1, by omega⟩) (w.rowSum r.castSucc 0)) +
    (∑ c : Fin (k + 1), wireEqEnergy (p ⟨j + c.1, by omega⟩) (w.rowSum (Fin.last j) c)) +
    wireEqEnergy (p ⟨j + (k + 1), by omega⟩) (w.rowCarry (Fin.last j))

/-- Number of `AND` constraints in the `(j + 1)`-by-`(k + 1)`-bit multiplier (`main.tex:722`). -/
def multiplierAndCount (jBits kBits : ℕ) : ℕ :=
  jBits * kBits

/-- Total number of adders in the `(j + 1)`-by-`(k + 1)`-bit multiplier (`main.tex:722`). -/
def multiplierAdderCount (jBits kBits : ℕ) : ℕ :=
  (jBits - 1) * kBits

/-- Number of half-adders in `multiplierQuboEnergy` for `jBits ≥ 2, kBits ≥ 2` (`main.tex:784`):
row 1 uses `2` half-adders (`kBitAdderTopZeroEnergy`), and each remaining row uses `1`. -/
def multiplierHalfAdderCount (jBits kBits : ℕ) : ℕ :=
  if jBits ≤ 1 then 0 else if kBits ≤ 1 then jBits - 1 else jBits

/-- Number of full-adders in `multiplierQuboEnergy` for `jBits ≥ 2, kBits ≥ 2` (`main.tex:784`). -/
def multiplierFullAdderCount (jBits kBits : ℕ) : ℕ :=
  multiplierAdderCount jBits kBits - multiplierHalfAdderCount jBits kBits

/-- Exact gate counts for the 3-bit binary multiplier (`main.tex:722, 784`):
`9` AND constraints, `3` half-adders, `3` full-adders (`6` adders total). -/
theorem threeBit_multiplier_gate_counts :
    multiplierAndCount 3 3 = 9 ∧
      multiplierAdderCount 3 3 = 6 ∧
      multiplierHalfAdderCount 3 3 = 3 ∧
      multiplierFullAdderCount 3 3 = 3 := by
  simp [multiplierAndCount, multiplierAdderCount, multiplierHalfAdderCount,
    multiplierFullAdderCount]

/-- Nonnegativity of `multiplierQuboEnergy`. -/
theorem multiplierQuboEnergy_nonneg (j k : ℕ) (a : BitString (k + 1)) (b : BitString (j + 1))
    (p : BitString ((j + 1) + (k + 1))) (w : MultiplierAux j k) :
    0 ≤ multiplierQuboEnergy j k a b p w := by
  unfold multiplierQuboEnergy
  have h1 : 0 ≤ ∑ r : Fin (j + 1), ∑ c : Fin (k + 1),
      andConstEnergy (b r) (a c) (w.partProd r c) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ andConstEnergy_nonneg _ _ _
  have h2 : 0 ≤ ∑ c : Fin (k + 1), wireEqEnergy (w.rowSum 0 c) (w.partProd 0 c) :=
    Finset.sum_nonneg fun _ _ ↦ wireEqEnergy_nonneg _ _
  have h3 : 0 ≤ wireEqEnergy (w.rowCarry 0) false := wireEqEnergy_nonneg _ _
  have h4 : 0 ≤ ∑ r : Fin j,
      if r.1 = 0 then
        kBitAdderTopZeroEnergy k (shiftRow (w.rowSum r.castSucc) (w.rowCarry r.castSucc))
          (w.partProd r.succ) (w.rowSum r.succ) (w.rowCarry r.succ)
          (w.adderCarry r) (w.adderAux r)
      else
        kBitAdderEnergy k (shiftRow (w.rowSum r.castSucc) (w.rowCarry r.castSucc))
          (w.partProd r.succ) (w.rowSum r.succ) (w.rowCarry r.succ)
          (w.adderCarry r) (w.adderAux r) :=
    Finset.sum_nonneg fun r _ ↦ by
      split_ifs
      · exact kBitAdderTopZeroEnergy_nonneg _ _ _ _ _ _ _
      · exact kBitAdderEnergy_nonneg _ _ _ _ _ _ _
  have h5 : 0 ≤ ∑ r : Fin j, wireEqEnergy (p ⟨r.1, by omega⟩) (w.rowSum r.castSucc 0) :=
    Finset.sum_nonneg fun _ _ ↦ wireEqEnergy_nonneg _ _
  have h6 : 0 ≤ ∑ c : Fin (k + 1),
      wireEqEnergy (p ⟨j + c.1, by omega⟩) (w.rowSum (Fin.last j) c) :=
    Finset.sum_nonneg fun _ _ ↦ wireEqEnergy_nonneg _ _
  have h7 : 0 ≤ wireEqEnergy (p ⟨j + (k + 1), by omega⟩) (w.rowCarry (Fin.last j)) :=
    wireEqEnergy_nonneg _ _
  linarith

private lemma partProd_val_eq {k : ℕ} (a : BitString (k + 1)) (br : Bool) :
    (BitString.equivFin (k + 1) (fun c ↦ br && a c) : ℕ) =
      br.toNat * (BitString.equivFin (k + 1) a : ℕ) := by
  rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum]
  cases br <;> simp

private lemma val_product_split (j k : ℕ) (p : BitString ((j + 1) + (k + 1))) :
    (BitString.equivFin ((j + 1) + (k + 1)) p : ℕ) =
      (∑ r : Fin j, (p ⟨r.1, by omega⟩).toNat * 2 ^ r.1) +
        2 ^ j * ((∑ c : Fin (k + 1), (p ⟨j + c.1, by omega⟩).toNat * 2 ^ c.1) +
          2 ^ (k + 1) * (p ⟨j + (k + 1), by omega⟩).toNat) := by
  rw [BitString.val_equivFin_eq_sum]
  have hsplit_top : ∑ i : Fin ((j + 1) + (k + 1)), (p i).toNat * 2 ^ i.1 =
      (∑ i : Fin (j + (k + 1)), (p ⟨i.1, by omega⟩).toNat * 2 ^ i.1) +
        (p ⟨j + (k + 1), by omega⟩).toNat * 2 ^ (j + (k + 1)) := by
    have heq : (j + 1) + (k + 1) = (j + (k + 1)) + 1 := by omega
    have hcong : ∑ i : Fin ((j + 1) + (k + 1)), (p i).toNat * 2 ^ i.1 =
        ∑ i : Fin ((j + (k + 1)) + 1),
          (p ((finCongr heq).symm i)).toNat * 2 ^ i.1 := by
      refine Finset.sum_equiv (finCongr heq) (fun _ ↦ by simp) fun i _ ↦ ?_
      simp
    rw [hcong, Fin.sum_univ_castSucc]
    rfl
  rw [hsplit_top, Fin.sum_univ_add]
  have h1 : ∑ i : Fin j, (p ⟨(Fin.castAdd (k + 1) i).1, by omega⟩).toNat *
      2 ^ (Fin.castAdd (k + 1) i).1 = ∑ r : Fin j, (p ⟨r.1, by omega⟩).toNat * 2 ^ r.1 :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  have h2 : ∑ c : Fin (k + 1), (p ⟨(Fin.natAdd j c).1, by omega⟩).toNat *
      2 ^ (Fin.natAdd j c).1 =
      2 ^ j * ∑ c : Fin (k + 1), (p ⟨j + c.1, by omega⟩).toNat * 2 ^ c.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Fin.val_natAdd, pow_add]
    ring
  rw [h1, h2, pow_add]
  ring

private lemma multiplier_row_invariant (j k : ℕ) (a : BitString (k + 1)) (b : BitString (j + 1))
    (u : Fin (j + 1) → BitString (k + 1)) (cRow : Fin (j + 1) → Bool)
    (hu0 : u 0 = fun c ↦ b 0 && a c)
    (hc0 : cRow 0 = false)
    (hstep : ∀ r : Fin j,
      (BitString.equivFin (k + 1) (shiftRow (u r.castSucc) (cRow r.castSucc)) : ℕ) +
        (BitString.equivFin (k + 1) (fun c ↦ b r.succ && a c) : ℕ) =
      (BitString.equivFin (k + 1) (u r.succ) : ℕ) + 2 ^ (k + 1) * (cRow r.succ).toNat) :
    ∀ (t : ℕ) (ht : t ≤ j),
      (∑ r : Fin t, (u ⟨r.1, by omega⟩ 0).toNat * 2 ^ r.1) +
        2 ^ t * ((BitString.equivFin (k + 1) (u ⟨t, by omega⟩) : ℕ) +
          2 ^ (k + 1) * (cRow ⟨t, by omega⟩).toNat) =
      (∑ r : Fin (t + 1), (b ⟨r.1, by omega⟩).toNat * 2 ^ r.1) *
        (BitString.equivFin (k + 1) a : ℕ) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, pow_zero, one_mul]
    have h0_eq : (⟨0, by omega⟩ : Fin (j + 1)) = 0 := rfl
    rw [h0_eq, hu0, hc0, partProd_val_eq]
    simp
  | succ t ih =>
    intro ht
    have iht := ih (by omega)
    let r : Fin j := ⟨t, by omega⟩
    have hr_cast : r.castSucc = ⟨t, by omega⟩ := rfl
    have hr_succ : r.succ = ⟨t + 1, by omega⟩ := rfl
    have hst := hstep r
    rw [hr_cast, hr_succ, partProd_val_eq] at hst
    have hsh := val_shiftRow (u ⟨t, by omega⟩) (cRow ⟨t, by omega⟩)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlow : ∑ i : Fin t, (u ⟨(i.castSucc : Fin (t + 1)).1, by omega⟩ 0).toNat *
        2 ^ (i.castSucc : Fin (t + 1)).1 =
        ∑ i : Fin t, (u ⟨i.1, by omega⟩ 0).toNat * 2 ^ i.1 :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    have hb_low : ∑ i : Fin (t + 1), (b ⟨(i.castSucc : Fin (t + 2)).1, by omega⟩).toNat *
        2 ^ (i.castSucc : Fin (t + 2)).1 =
        ∑ i : Fin (t + 1), (b ⟨i.1, by omega⟩).toNat * 2 ^ i.1 :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hlow, hb_low]
    simp only [Fin.val_last, pow_succ]
    have hlast_b : (⟨t + 1, by omega⟩ : Fin (j + 1)) = r.succ := rfl
    rw [hlast_b]
    calc (∑ i : Fin t, (u ⟨i.1, by omega⟩ 0).toNat * 2 ^ i.1) +
            (u ⟨t, by omega⟩ 0).toNat * 2 ^ t +
          2 ^ t * 2 * ((BitString.equivFin (k + 1) (u ⟨t + 1, by omega⟩) : ℕ) +
            2 ^ (k + 1) * (cRow ⟨t + 1, by omega⟩).toNat)
        = (∑ i : Fin t, (u ⟨i.1, by omega⟩ 0).toNat * 2 ^ i.1) +
          2 ^ t * ((u ⟨t, by omega⟩ 0).toNat +
            2 * (BitString.equivFin (k + 1)
              (shiftRow (u ⟨t, by omega⟩) (cRow ⟨t, by omega⟩)) : ℕ)) +
          (b r.succ).toNat * (2 ^ t * 2) * (BitString.equivFin (k + 1) a : ℕ) := by
            rw [← hst, ← hlast_b]; ring
      _ = (∑ i : Fin t, (u ⟨i.1, by omega⟩ 0).toNat * 2 ^ i.1) +
          2 ^ t * ((BitString.equivFin (k + 1) (u ⟨t, by omega⟩) : ℕ) +
            2 ^ (k + 1) * (cRow ⟨t, by omega⟩).toNat) +
          (b r.succ).toNat * (2 ^ t * 2) * (BitString.equivFin (k + 1) a : ℕ) := by
            rw [← hsh]
      _ = ((∑ i : Fin (t + 1), (b ⟨i.1, by omega⟩).toNat * 2 ^ i.1) +
            (b r.succ).toNat * (2 ^ t * 2)) * (BitString.equivFin (k + 1) a : ℕ) := by
            rw [iht]; ring

/-- Forward ripple-addition row builder for constructing the canonical zero-energy witness
of the `(j + 1)`-by-`(k + 1)`-bit multiplier QUBO. -/
private def multBuildRow (j k : ℕ) (a : BitString (k + 1)) (b : BitString (j + 1)) :
    (t : ℕ) → t ≤ j → BitString (k + 1) × Bool
  | 0, _ => (fun c ↦ b 0 && a c, false)
  | t + 1, ht =>
    let prev := multBuildRow j k a b t (by omega)
    let res := rippleAddBits (k + 1) (shiftRow prev.1 prev.2)
      (fun c ↦ b ⟨t + 1, by omega⟩ && a c) false
    (res.1, res.2 (Fin.last (k + 1)))

/-- Soundness and completeness of the `(j + 1)`-by-`(k + 1)`-bit binary array multiplier QUBO
(`main.tex:722-724, 784`): there exists an auxiliary wire assignment achieving zero energy
if and only if `a * b = p` as unsigned binary integers (`Cslib.BitString.equivFin`). -/
theorem exists_multiplierQuboEnergy_eq_zero_iff (j k : ℕ)
    (a : BitString (k + 1)) (b : BitString (j + 1)) (p : BitString ((j + 1) + (k + 1))) :
    (∃ w : MultiplierAux j k, multiplierQuboEnergy j k a b p w = 0) ↔
      (BitString.equivFin (k + 1) a : ℕ) * (BitString.equivFin (j + 1) b : ℕ) =
        (BitString.equivFin ((j + 1) + (k + 1)) p : ℕ) := by
  constructor
  · rintro ⟨w, h0⟩
    unfold multiplierQuboEnergy at h0
    have h1_nn : 0 ≤ ∑ r : Fin (j + 1), ∑ c : Fin (k + 1),
        andConstEnergy (b r) (a c) (w.partProd r c) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ andConstEnergy_nonneg _ _ _
    have h2_nn : 0 ≤ ∑ c : Fin (k + 1), wireEqEnergy (w.rowSum 0 c) (w.partProd 0 c) :=
      Finset.sum_nonneg fun _ _ ↦ wireEqEnergy_nonneg _ _
    have h3_nn : 0 ≤ wireEqEnergy (w.rowCarry 0) false := wireEqEnergy_nonneg _ _
    have h4_nn : 0 ≤ ∑ r : Fin j,
        if r.1 = 0 then
          kBitAdderTopZeroEnergy k (shiftRow (w.rowSum r.castSucc) (w.rowCarry r.castSucc))
            (w.partProd r.succ) (w.rowSum r.succ) (w.rowCarry r.succ)
            (w.adderCarry r) (w.adderAux r)
        else
          kBitAdderEnergy k (shiftRow (w.rowSum r.castSucc) (w.rowCarry r.castSucc))
            (w.partProd r.succ) (w.rowSum r.succ) (w.rowCarry r.succ)
            (w.adderCarry r) (w.adderAux r) :=
      Finset.sum_nonneg fun r _ ↦ by
        split_ifs
        · exact kBitAdderTopZeroEnergy_nonneg _ _ _ _ _ _ _
        · exact kBitAdderEnergy_nonneg _ _ _ _ _ _ _
    have h5_nn : 0 ≤ ∑ r : Fin j, wireEqEnergy (p ⟨r.1, by omega⟩) (w.rowSum r.castSucc 0) :=
      Finset.sum_nonneg fun _ _ ↦ wireEqEnergy_nonneg _ _
    have h6_nn : 0 ≤ ∑ c : Fin (k + 1),
        wireEqEnergy (p ⟨j + c.1, by omega⟩) (w.rowSum (Fin.last j) c) :=
      Finset.sum_nonneg fun _ _ ↦ wireEqEnergy_nonneg _ _
    have h7_nn : 0 ≤ wireEqEnergy (p ⟨j + (k + 1), by omega⟩) (w.rowCarry (Fin.last j)) :=
      wireEqEnergy_nonneg _ _
    have h1 : ∑ r : Fin (j + 1), ∑ c : Fin (k + 1),
        andConstEnergy (b r) (a c) (w.partProd r c) = 0 := by linarith
    have h2 : ∑ c : Fin (k + 1), wireEqEnergy (w.rowSum 0 c) (w.partProd 0 c) = 0 := by linarith
    have h3 : wireEqEnergy (w.rowCarry 0) false = 0 := by linarith
    have h4 : ∑ r : Fin j,
        (if r.1 = 0 then
          kBitAdderTopZeroEnergy k (shiftRow (w.rowSum r.castSucc) (w.rowCarry r.castSucc))
            (w.partProd r.succ) (w.rowSum r.succ) (w.rowCarry r.succ)
            (w.adderCarry r) (w.adderAux r)
        else
          kBitAdderEnergy k (shiftRow (w.rowSum r.castSucc) (w.rowCarry r.castSucc))
            (w.partProd r.succ) (w.rowSum r.succ) (w.rowCarry r.succ)
            (w.adderCarry r) (w.adderAux r)) = 0 := by linarith
    have h5 : ∑ r : Fin j, wireEqEnergy (p ⟨r.1, by omega⟩) (w.rowSum r.castSucc 0) = 0 := by
      linarith
    have h6 : ∑ c : Fin (k + 1),
        wireEqEnergy (p ⟨j + c.1, by omega⟩) (w.rowSum (Fin.last j) c) = 0 := by linarith
    have h7 : wireEqEnergy (p ⟨j + (k + 1), by omega⟩) (w.rowCarry (Fin.last j)) = 0 := by linarith
    have hpp : ∀ r c, w.partProd r c = (b r && a c) := by
      intro r c
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ andConstEnergy_nonneg _ _ _)).1 h1 r (Finset.mem_univ r)
      have hc0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ andConstEnergy_nonneg _ _ _)).1 hr0 c (Finset.mem_univ c)
      exact (andConstEnergy_eq_zero_iff _ _ _).1 hc0
    have hu0 : w.rowSum 0 = fun c ↦ b 0 && a c := by
      ext c
      have hc := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ wireEqEnergy_nonneg _ _)).1
        h2 c (Finset.mem_univ c)
      rw [(wireEqEnergy_eq_zero_iff _ _).1 hc, hpp]
    have hc0 : w.rowCarry 0 = false := (wireEqEnergy_eq_zero_iff _ _).1 h3
    have hstep : ∀ r : Fin j,
        (BitString.equivFin (k + 1) (shiftRow (w.rowSum r.castSucc) (w.rowCarry r.castSucc)) : ℕ) +
          (BitString.equivFin (k + 1) (fun c ↦ b r.succ && a c) : ℕ) =
        (BitString.equivFin (k + 1) (w.rowSum r.succ) : ℕ) +
          2 ^ (k + 1) * (w.rowCarry r.succ).toNat := by
      intro r
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ ↦ by
        split_ifs
        · exact kBitAdderTopZeroEnergy_nonneg _ _ _ _ _ _ _
        · exact kBitAdderEnergy_nonneg _ _ _ _ _ _ _)).1 h4 r (Finset.mem_univ r)
      have hpp_r : w.partProd r.succ = fun c ↦ b r.succ && a c := funext (hpp r.succ)
      rw [← hpp_r]
      by_cases hrz : r.1 = 0
      · simp only [hrz, ↓reduceIte] at hr0
        have hr_zero : r.castSucc = 0 := by apply Fin.ext; simpa using hrz
        have hxtop : k = 0 ∨
            shiftRow (w.rowSum r.castSucc) (w.rowCarry r.castSucc) (Fin.last k) = false := by
          right
          simp [shiftRow, hr_zero, hc0]
        exact (exists_kBitAdderTopZeroEnergy_eq_zero_iff k _ _ _ hxtop _).1
          ⟨w.adderCarry r, w.adderAux r, hr0⟩
      · simp only [hrz, ↓reduceIte] at hr0
        exact (exists_kBitAdderEnergy_eq_zero_iff k _ _ _ _).1
          ⟨w.adderCarry r, w.adderAux r, hr0⟩
    have hinv := multiplier_row_invariant j k a b w.rowSum w.rowCarry hu0 hc0 hstep j le_rfl
    have hp_low : ∀ r : Fin j, p ⟨r.1, by omega⟩ = w.rowSum r.castSucc 0 := fun r ↦
      (wireEqEnergy_eq_zero_iff _ _).1 ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ wireEqEnergy_nonneg _ _)).1 h5 r (Finset.mem_univ r))
    have hp_mid : ∀ c : Fin (k + 1), p ⟨j + c.1, by omega⟩ = w.rowSum (Fin.last j) c := fun c ↦
      (wireEqEnergy_eq_zero_iff _ _).1 ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ wireEqEnergy_nonneg _ _)).1 h6 c (Finset.mem_univ c))
    have hp_top : p ⟨j + (k + 1), by omega⟩ = w.rowCarry (Fin.last j) :=
      (wireEqEnergy_eq_zero_iff _ _).1 h7
    rw [val_product_split]
    have hs_low : ∑ r : Fin j, (p ⟨r.1, by omega⟩).toNat * 2 ^ r.1 =
        ∑ r : Fin j, (w.rowSum ⟨r.1, by omega⟩ 0).toNat * 2 ^ r.1 :=
      Finset.sum_congr rfl fun r _ ↦ by rw [hp_low r]; rfl
    have hs_mid : ∑ c : Fin (k + 1), (p ⟨j + c.1, by omega⟩).toNat * 2 ^ c.1 =
        (BitString.equivFin (k + 1) (w.rowSum (Fin.last j)) : ℕ) := by
      rw [BitString.val_equivFin_eq_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [hp_mid c]
    have hb_sum : ∑ r : Fin (j + 1), (b ⟨r.1, by omega⟩).toNat * 2 ^ r.1 =
        (BitString.equivFin (j + 1) b : ℕ) := by
      rw [BitString.val_equivFin_eq_sum]
    rw [hs_low, hs_mid, hp_top]
    have hlast_j : (⟨j, by omega⟩ : Fin (j + 1)) = Fin.last j := rfl
    rw [hlast_j, hb_sum] at hinv
    linarith [mul_comm (BitString.equivFin (k + 1) a : ℕ) (BitString.equivFin (j + 1) b : ℕ)]
  · intro hmul
    let pp : Fin (j + 1) → BitString (k + 1) := fun r c ↦ b r && a c
    let u : Fin (j + 1) → BitString (k + 1) :=
      fun r ↦ (multBuildRow j k a b r.1 (Nat.le_of_lt_succ r.2)).1
    let cRow : Fin (j + 1) → Bool :=
      fun r ↦ (multBuildRow j k a b r.1 (Nat.le_of_lt_succ r.2)).2
    have hu0 : u 0 = fun c ↦ b 0 && a c := rfl
    have hc0 : cRow 0 = false := rfl
    have hstep : ∀ r : Fin j,
        (BitString.equivFin (k + 1) (shiftRow (u r.castSucc) (cRow r.castSucc)) : ℕ) +
          (BitString.equivFin (k + 1) (pp r.succ) : ℕ) =
        (BitString.equivFin (k + 1) (u r.succ) : ℕ) + 2 ^ (k + 1) * (cRow r.succ).toNat := by
      intro r
      have hspec := rippleAddBits_spec (k + 1)
        (shiftRow (u r.castSucc) (cRow r.castSucc)) (pp r.succ) false
      have harith := ripple_arith_of_bitwise (k + 1) _ _ _ _ hspec.2
      rw [hspec.1, Bool.toNat_false, add_zero] at harith
      exact harith
    have hinv := multiplier_row_invariant j k a b u cRow hu0 hc0 hstep j le_rfl
    let pBuild : BitString ((j + 1) + (k + 1)) := fun i ↦
      if hi : i.1 < j then u ⟨i.1, by omega⟩ 0
      else if hi2 : i.1 < j + (k + 1) then u (Fin.last j) ⟨i.1 - j, by omega⟩
      else cRow (Fin.last j)
    have hpBuild_val : (BitString.equivFin ((j + 1) + (k + 1)) pBuild : ℕ) =
        (BitString.equivFin (k + 1) a : ℕ) * (BitString.equivFin (j + 1) b : ℕ) := by
      rw [val_product_split]
      have hlow : ∑ r : Fin j, (pBuild ⟨r.1, by omega⟩).toNat * 2 ^ r.1 =
          ∑ r : Fin j, (u ⟨r.1, by omega⟩ 0).toNat * 2 ^ r.1 :=
        Finset.sum_congr rfl fun r _ ↦ by simp [pBuild, r.2]
      have hmid : ∑ c : Fin (k + 1), (pBuild ⟨j + c.1, by omega⟩).toNat * 2 ^ c.1 =
          (BitString.equivFin (k + 1) (u (Fin.last j)) : ℕ) := by
        rw [BitString.val_equivFin_eq_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have h1 : ¬ (j + c.1 < j) := by omega
        have h2 : j + c.1 < j + (k + 1) := by omega
        simp [pBuild, h1, h2]
      have htop : pBuild ⟨j + (k + 1), by omega⟩ = cRow (Fin.last j) := by
        have h1 : ¬ (j + (k + 1) < j) := by omega
        simp [pBuild, h1]
      have hb_sum : ∑ r : Fin (j + 1), (b ⟨r.1, by omega⟩).toNat * 2 ^ r.1 =
          (BitString.equivFin (j + 1) b : ℕ) := by
        rw [BitString.val_equivFin_eq_sum]
      rw [hlow, hmid, htop]
      have hlast_j : (⟨j, by omega⟩ : Fin (j + 1)) = Fin.last j := rfl
      rw [hlast_j, hb_sum] at hinv
      linarith [mul_comm (BitString.equivFin (k + 1) a : ℕ) (BitString.equivFin (j + 1) b : ℕ)]
    have hp_eq : p = pBuild := by
      apply (BitString.equivFin ((j + 1) + (k + 1))).injective
      apply Fin.ext
      omega
    have hrow_ex : ∀ r : Fin j, ∃ (car : Fin k → Bool) (aux : Fin (k + 1) → Fin 5 → Bool),
        (if r.1 = 0 then
          kBitAdderTopZeroEnergy k (shiftRow (u r.castSucc) (cRow r.castSucc))
            (pp r.succ) (u r.succ) (cRow r.succ) car aux
        else
          kBitAdderEnergy k (shiftRow (u r.castSucc) (cRow r.castSucc))
            (pp r.succ) (u r.succ) (cRow r.succ) car aux) = 0 := by
      intro r
      by_cases hrz : r.1 = 0
      · simp only [hrz, ↓reduceIte]
        have hr_zero : r.castSucc = 0 := by apply Fin.ext; simpa using hrz
        have hxtop : k = 0 ∨
            shiftRow (u r.castSucc) (cRow r.castSucc) (Fin.last k) = false := by
          right; simp [shiftRow, hr_zero, hc0]
        exact (exists_kBitAdderTopZeroEnergy_eq_zero_iff k _ _ _ hxtop _).2 (hstep r)
      · simp only [hrz, ↓reduceIte]
        exact (exists_kBitAdderEnergy_eq_zero_iff k _ _ _ _).2 (hstep r)
    choose adderCarry adderAux hadder using hrow_ex
    refine ⟨⟨pp, u, cRow, adderCarry, adderAux⟩, ?_⟩
    unfold multiplierQuboEnergy
    have h1 : ∑ r : Fin (j + 1), ∑ c : Fin (k + 1), andConstEnergy (b r) (a c) (pp r c) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦
        (andConstEnergy_eq_zero_iff _ _ _).2 rfl
    have h2 : ∑ c : Fin (k + 1), wireEqEnergy (u 0 c) (pp 0 c) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ (wireEqEnergy_eq_zero_iff _ _).2 rfl
    have h3 : wireEqEnergy (cRow 0) false = 0 := (wireEqEnergy_eq_zero_iff _ _).2 rfl
    have h4 : ∑ r : Fin j,
        (if r.1 = 0 then
          kBitAdderTopZeroEnergy k (shiftRow (u r.castSucc) (cRow r.castSucc))
            (pp r.succ) (u r.succ) (cRow r.succ) (adderCarry r) (adderAux r)
        else
          kBitAdderEnergy k (shiftRow (u r.castSucc) (cRow r.castSucc))
            (pp r.succ) (u r.succ) (cRow r.succ) (adderCarry r) (adderAux r)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ hadder r
    have h5 : ∑ r : Fin j, wireEqEnergy (p ⟨r.1, by omega⟩) (u r.castSucc 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ (wireEqEnergy_eq_zero_iff _ _).2 (by
        rw [hp_eq]; simp [pBuild, r.2]; rfl)
    have h6 : ∑ c : Fin (k + 1), wireEqEnergy (p ⟨j + c.1, by omega⟩) (u (Fin.last j) c) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ (wireEqEnergy_eq_zero_iff _ _).2 (by
        rw [hp_eq]
        have h1' : ¬ (j + c.1 < j) := by omega
        have h2' : j + c.1 < j + (k + 1) := by omega
        simp [pBuild, h1', h2'])
    have h7 : wireEqEnergy (p ⟨j + (k + 1), by omega⟩) (cRow (Fin.last j)) = 0 :=
      (wireEqEnergy_eq_zero_iff _ _).2 (by
        rw [hp_eq]
        have h1' : ¬ (j + (k + 1) < j) := by omega
        simp [pBuild, h1'])
    linarith

/-- Integer factoring via the multi-bit binary multiplier QUBO (`main.tex:723-724`):
fixing the output bits `p` to the binary encoding of a target integer `P < 2^((j + 1) + (k + 1))`,
zero-energy states `(a, b, w)` correspond identically to factorizations `a * b = P`. -/
theorem integer_factoring_via_multiplier_qubo (j k P : ℕ)
    (hP : P < 2 ^ ((j + 1) + (k + 1))) (a : BitString (k + 1)) (b : BitString (j + 1)) :
    (∃ w : MultiplierAux j k,
      multiplierQuboEnergy j k a b ((BitString.equivFin ((j + 1) + (k + 1))).symm ⟨P, hP⟩) w = 0) ↔
    (BitString.equivFin (k + 1) a : ℕ) * (BitString.equivFin (j + 1) b : ℕ) = P := by
  rw [exists_multiplierQuboEnergy_eq_zero_iff]
  simp

/-- Non-degenerate 3-bit integer factoring witness (`4 * 3 = 12`, `main.tex:723-724, 784`):
`a = 4` (`100₂`), `b = 3` (`011₂`), and fixed 6-bit product `P = 12` (`001100₂`) admit a
zero-energy assignment of the 3-bit binary multiplier QUBO. -/
theorem threeBit_factoring_twelve_witness :
    let a : BitString 3 := (BitString.equivFin 3).symm ⟨4, by norm_num⟩
    let b : BitString 3 := (BitString.equivFin 3).symm ⟨3, by norm_num⟩
    ∃ w : MultiplierAux 2 2,
      multiplierQuboEnergy 2 2 a b ((BitString.equivFin 6).symm ⟨12, by norm_num⟩) w = 0 := by
  intro a b
  rw [integer_factoring_via_multiplier_qubo]
  simp [a, b]

end Papers.arxiv_2103_01708
