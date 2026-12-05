module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Corrente, "Translation of Quantum
   Circuits into Quantum Turing Machines for Deutsch and Deutsch-Jozsa Problems",
   arXiv:2101.02203, https://arxiv.org/abs/2101.02203, DOI:
   https://doi.org/10.32604/jqc.2020.014586. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import CslibFrontier.Computability.QueryComplexity.DeutschJozsa
public import CslibFrontier.Computability.QueryComplexity.Quantum.DeutschJozsa
public import CslibFrontier.Foundations.Data.BitString.Balanced
public import CslibFrontier.Foundations.Quantum.HadamardTransform
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Circuits for the Deutsch and Deutsch-Jozsa Problems

This module formalizes Sections 3, 4, and 5 of Giuseppe Corrente, *Translation of Quantum Circuits
into Quantum Turing Machines for Deutsch and Deutsch-Jozsa Problems* (`arXiv:2101.02203`):

- **Section 3 (Deutsch problem):** Classification of the four Boolean functions
  `{0, 1} → {0, 1}` (`card_bool_to_bool`, `bool_fun_cases`, `card_constant_and_balanced_bool`)
  into two constant and two balanced (bijective) functions, and the classical deterministic query
  lower bounds (`classical_deutsch_complexity`: `2` queries for Deutsch;
  `classical_deutschJozsa_complexity`: `2^(m - 1) + 1` for Deutsch-Jozsa) recalled from
  `Cslib.QueryComplexity`.
- **Section 4 (Oracle gate `U_f` and one-step evaluation):** Construction of the coherent XOR
  oracle gate `U_f : |x, y⟩ ↦ |x, y ⊕ f(x)⟩` (Eq. 1) via `Cslib.Quantum.xorQuery`, unitarity and
  involutivity `U_f U_f = I` (Figure 2), and full amplitude/measurement analysis of the one-step
  evaluation circuit `U_f (H ⊗ I) |0, 0⟩` (Figure 3).
- **Section 5 (Deutsch and Deutsch-Jozsa circuits):** Construction of the Hadamard layer
  `hadamardLayer` on `Cslib.Quantum.Circuit`, the Deutsch circuit
  `(H ⊗ I) U_f (H ⊗ H) |0, 1⟩` (Figure 4, Eqs. 2–4), and the `m`-input (`m + 1`-qubit)
  Deutsch-Jozsa circuit `(H^{⊗ m} ⊗ I) U_f H^{⊗ (m + 1)} |0^m, 1⟩`, with exact intermediate
  state formulas, measurement probabilities, and exact agreement with the upstream
  `Cslib.Quantum.deutschJozsa_regProb_eq_bitVal` phase-oracle model.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2101_02203

open Finset Matrix Cslib.Quantum Cslib.BitString Cslib.QueryComplexity

/-! ### Section 3: Constant and balanced Boolean functions -/

/-- A Boolean function `f : ι → Bool` is **constant** if all inputs map to the same bit. -/
def IsConstant {ι : Type*} (f : ι → Bool) : Prop :=
  ∃ c : Bool, ∀ x : ι, f x = c

/-- Every constant function `fun _ ↦ c` satisfies `IsConstant`. -/
theorem isConstant_const {ι : Type*} (c : Bool) : IsConstant (fun _ : ι ↦ c) :=
  ⟨c, fun _ ↦ rfl⟩

/-- A Boolean function `f : ι → Bool` is **balanced** if exactly half of its inputs map to `true`
(re-exported from `Cslib.BitString.IsBalanced`). -/
abbrev IsBalanced {ι : Type*} [Fintype ι] (f : ι → Bool) : Prop :=
  Cslib.BitString.IsBalanced f

/-- Equivalence between `IsBalanced` and `Cslib.BitString.IsBalanced`. -/
theorem isBalanced_iff_cslib {ι : Type*} [Fintype ι] (f : ι → Bool) :
    IsBalanced f ↔ Cslib.BitString.IsBalanced f := by
  simp [IsBalanced]

/-- A function `f : Bool → Bool` is constant iff `f false = f true`. -/
theorem isConstant_bool_iff (f : Bool → Bool) :
    IsConstant f ↔ f false = f true := by
  constructor
  · rintro ⟨c, hc⟩
    rw [hc false, hc true]
  · intro h
    refine ⟨f false, fun x ↦ ?_⟩
    cases x
    · rfl
    · exact h.symm

/-- A function `f : Bool → Bool` is balanced iff `f false ≠ f true`. -/
theorem isBalanced_bool_iff (f : Bool → Bool) :
    IsBalanced f ↔ f false ≠ f true := by
  rw [IsBalanced, Cslib.BitString.isBalanced_iff, Cslib.BitString.weight]
  have hcard : #{i : Bool | f i = true} =
      (if f false = true then 1 else 0) + (if f true = true then 1 else 0) := by
    rw [Finset.card_filter, Fintype.univ_bool, sum_pair Bool.false_ne_true.symm, add_comm]
  rw [hcard, Fintype.card_bool]
  cases hf0 : f false <;> cases hf1 : f true <;> simp

/-- A function `f : Bool → Bool` is balanced iff it is bijective (one-to-one and reversible,
Section 3). -/
theorem isBalanced_bool_iff_bijective (f : Bool → Bool) :
    IsBalanced f ↔ Function.Bijective f := by
  rw [isBalanced_bool_iff]
  constructor
  · intro h
    refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
    · cases a <;> cases b <;> simp_all
    · cases hf0 : f false <;> cases hf1 : f true
      · exact absurd (hf0.trans hf1.symm) h
      · cases b
        · exact ⟨false, hf0⟩
        · exact ⟨true, hf1⟩
      · cases b
        · exact ⟨true, hf1⟩
        · exact ⟨false, hf0⟩
      · exact absurd (hf0.trans hf1.symm) h
  · intro ⟨hinj, _⟩ h
    exact Bool.false_ne_true (hinj h)

/-- There are exactly 4 functions `Bool → Bool` (Section 3). -/
theorem card_bool_to_bool : Fintype.card (Bool → Bool) = 4 := by
  decide

/-- Every function `f : Bool → Bool` is one of the four functions: constant `false`,
constant `true`, identity `id`, or negation `not` (Section 3). -/
theorem bool_fun_cases (f : Bool → Bool) :
    f = (fun _ ↦ false) ∨ f = (fun _ ↦ true) ∨ f = id ∨ f = not := by
  cases hf0 : f false <;> cases hf1 : f true
  · left; funext x; cases x <;> assumption
  · right; right; left; funext x; cases x <;> simp [hf0, hf1]
  · right; right; right; funext x; cases x <;> simp [hf0, hf1]
  · right; left; funext x; cases x <;> assumption

/-- Every function `f : Bool → Bool` is either constant or balanced, and never both. -/
theorem bool_fun_isConstant_xor_isBalanced (f : Bool → Bool) :
    (IsConstant f ∨ IsBalanced f) ∧ ¬(IsConstant f ∧ IsBalanced f) := by
  rw [isConstant_bool_iff, isBalanced_bool_iff]
  exact ⟨em _, fun ⟨h1, h2⟩ ↦ h2 h1⟩

/-- Exactly two of the four functions `Bool → Bool` are constant and two are balanced. -/
theorem card_constant_and_balanced_bool :
    (univ.filter (fun f : Bool → Bool ↦ f false = f true)).card = 2 ∧
    (univ.filter (fun f : Bool → Bool ↦ f false ≠ f true)).card = 2 := by
  decide

/-- A one-bit function `f : Bool → Bool` lifted to `Fin 1 → Bool` is constant iff `f` is
constant. -/
theorem isConstant_fin1_iff (f : Bool → Bool) :
    IsConstant (fun x : Fin 1 → Bool ↦ f (x 0)) ↔ IsConstant f := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun b ↦ hc (fun _ ↦ b)⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, fun x ↦ hc (x 0)⟩

/-- A one-bit function `f : Bool → Bool` lifted to `Fin 1 → Bool` is balanced iff `f` is
balanced. -/
theorem isBalanced_fin1_iff (f : Bool → Bool) :
    IsBalanced (fun x : Fin 1 → Bool ↦ f (x 0)) ↔ IsBalanced f := by
  rw [IsBalanced, IsBalanced, Cslib.BitString.isBalanced_iff, Cslib.BitString.isBalanced_iff,
    Cslib.BitString.weight, Cslib.BitString.weight]
  have heq : #{x : Fin 1 → Bool | f (x 0) = true} = #{b : Bool | f b = true} := by
    refine Finset.card_bij (fun x _ ↦ x 0) ?_ ?_ ?_
    · intro x hx
      simpa using hx
    · intro x₁ _ x₂ _ h
      funext i
      fin_cases i
      exact h
    · intro b hb
      exact ⟨fun _ ↦ b, by simpa using hb, rfl⟩
  have hcard : Fintype.card (Fin 1 → Bool) = Fintype.card Bool := by decide
  rw [heq, hcard]

/-- Classical deterministic query complexity of the Deutsch problem (`n = 1`): every deterministic
decision tree solving Deutsch needs at least 2 queries, and 2 queries are optimal (Section 3,
recalled from `Cslib.QueryComplexity.isLeast_complexity_solvesDeutschJozsa`). -/
theorem classical_deutsch_complexity :
    IsLeast {d | ∃ F : (Bool → Bool) → Bool,
      SolvesDeutschJozsa F ∧ Cslib.DecisionTree.complexity F = d} 2 := by
  simpa using isLeast_complexity_solvesDeutschJozsa (ι := Bool) (m := 1) (by decide) (by omega)

/-- Classical deterministic query complexity of the Deutsch-Jozsa problem on `m ≥ 1` input bits:
exactly `2 ^ (m - 1) + 1` deterministic queries are necessary and sufficient in the worst case
(Section 5, recalled from `Cslib.QueryComplexity.isLeast_complexity_solvesDeutschJozsa`). -/
theorem classical_deutschJozsa_complexity {m : ℕ} (hm : 0 < m) :
    IsLeast {d | ∃ F : ((Fin m → Bool) → Bool) → Bool,
      SolvesDeutschJozsa F ∧ Cslib.DecisionTree.complexity F = d} (2 ^ (m - 1) + 1) := by
  refine isLeast_complexity_solvesDeutschJozsa (ι := Fin m → Bool) (m := 2 ^ (m - 1)) ?_ ?_
  · rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_succ', Nat.sub_add_cancel hm]
  · positivity

/-! ### Helper bitstring splitting for `(m + 1)`-qubit registers -/

/-- Equivalence splitting an `(m + 1)`-qubit basis string into its first `m` input qubits and its
last control/target qubit `Fin.last m`. -/
def splitLastEquiv (m : ℕ) : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
  (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Bool)).symm.trans (Equiv.prodComm Bool (Fin m → Bool))

/-- Evaluating `splitLastEquiv m` extracts the `m`-bit prefix and the last bit. -/
@[simp]
theorem splitLastEquiv_apply (m : ℕ) (w : Fin (m + 1) → Bool) :
    splitLastEquiv m w = (Fin.init w, w (Fin.last m)) := by
  simp [splitLastEquiv]

/-- The inverse of `splitLastEquiv m` appends the last bit via `Fin.snoc`. -/
@[simp]
theorem splitLastEquiv_symm_apply (m : ℕ) (x : Fin m → Bool) (y : Bool) :
    (splitLastEquiv m).symm (x, y) = Fin.snoc (α := fun _ ↦ Bool) x y := by
  simp [splitLastEquiv]

/-- Construct a 2-bit string `|a, b⟩ : Fin 2 → Bool` from top bit `a` and bottom bit `b`. -/
def pairBits (a b : Bool) : Fin 2 → Bool :=
  Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ a) b

/-- The top bit of `pairBits a b` is `a`. -/
@[simp]
theorem pairBits_zero (a b : Bool) : pairBits a b 0 = a := by
  simp [pairBits]

/-- The bottom bit of `pairBits a b` is `b`. -/
@[simp]
theorem pairBits_one (a b : Bool) : pairBits a b 1 = b := by
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [pairBits, h1, Fin.snoc_last]

/-- Extensionality characterization for `pairBits`. -/
theorem pairBits_eq_iff (a₁ b₁ a₂ b₂ : Bool) :
    pairBits a₁ b₁ = pairBits a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every 2-bit string equals `pairBits (w 0) (w 1)`. -/
theorem fin2_eq_pairBits (w : Fin 2 → Bool) : w = pairBits (w 0) (w 1) := by
  funext i
  fin_cases i
  · simp
  · simp

/-- The initial basis string `|0^m, 1⟩` for the `m`-input (`(m + 1)`-qubit) Deutsch-Jozsa
algorithm. -/
def deutschJozsaInitBits (m : ℕ) : Fin (m + 1) → Bool :=
  Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin m ↦ false) true

/-- The first `m` bits of `deutschJozsaInitBits m` are `false` (`0`). -/
@[simp]
theorem deutschJozsaInitBits_castSucc (m : ℕ) (i : Fin m) :
    deutschJozsaInitBits m i.castSucc = false := by
  simp [deutschJozsaInitBits]

/-- The last bit of `deutschJozsaInitBits m` is `true` (`1`). -/
@[simp]
theorem deutschJozsaInitBits_last (m : ℕ) :
    deutschJozsaInitBits m (Fin.last m) = true := by
  simp [deutschJozsaInitBits]

/-- For `m = 1`, `deutschJozsaInitBits 1` is `|0, 1⟩`. -/
theorem deutschJozsaInitBits_one : deutschJozsaInitBits 1 = pairBits false true := by
  simp [deutschJozsaInitBits, pairBits]

/-! ### Section 4: The oracle gate `U_f` and one-step evaluation -/

/-- The quantum oracle gate `U_f : |x, y⟩ ↦ |x, y ⊕ f(x)⟩` on `m + 1` qubits (Eq. 1), realized
directly as a `Cslib.Quantum.xorQuery` placed gate on all `m + 1` wires. -/
noncomputable def oracleGate {m : ℕ} (f : (Fin m → Bool) → Bool) : PlacedGate (m + 1) :=
  xorQuery (fun x (_ : Fin 1) ↦ f x) (Function.Embedding.refl (Fin (m + 1)))

private theorem queryRegisters_refl_symm {m : ℕ} (x : Fin m → Bool) (y : Bool)
    (w : {j : Fin (m + 1) // ¬∃ i : Fin (m + 1), i = j} → Bool) :
    (queryRegisters (a := m) (b := 1) (Function.Embedding.refl (Fin (m + 1)))).symm
        (x, fun _ ↦ y, w) = Fin.snoc (α := fun _ ↦ Bool) x y := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have h := queryRegisters_symm_response (a := m) (b := 1)
      (Function.Embedding.refl (Fin (m + 1))) x (fun _ ↦ y) w 0
    have hfl : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext (by simp)
    rw [Fin.snoc_last]
    simpa [hfl] using h
  · have h := queryRegisters_symm_query (a := m) (b := 1)
      (Function.Embedding.refl (Fin (m + 1))) x (fun _ ↦ y) w j
    have hcs : Fin.castAdd 1 j = j.castSucc := Fin.ext rfl
    rw [Fin.snoc_castSucc]
    simpa [hcs] using h

/-- Equation (1): `U_f` maps every computational basis state `|x, y⟩` to `|x, y ⊕ f(x)⟩`. -/
theorem oracleGate_eval_ket {m : ℕ} (f : (Fin m → Bool) → Bool) (x : Fin m → Bool) (y : Bool) :
    (oracleGate f).eval (ket (Fin.snoc (α := fun _ ↦ Bool) x y)) =
      ket (Fin.snoc (α := fun _ ↦ Bool) x (y ^^ f x)) := by
  let w0 : {j : Fin (m + 1) // ¬∃ i : Fin (m + 1), i = j} → Bool := fun j ↦
    False.elim (j.2 ⟨j.1, rfl⟩)
  have h1 := xorQuery_eval_ket (fun x (_ : Fin 1) ↦ f x)
    (Function.Embedding.refl (Fin (m + 1))) x (fun _ ↦ y) w0
  rw [queryRegisters_refl_symm] at h1
  have hadd : (fun _ : Fin 1 ↦ y) + (fun _ : Fin 1 ↦ f x) = fun _ : Fin 1 ↦ y ^^ f x := rfl
  rw [hadd, queryRegisters_refl_symm] at h1
  exact h1

/-- Coordinate-wise action of `U_f` on an arbitrary `(m + 1)`-qubit superposition `ψ`. -/
theorem oracleGate_eval_apply {m : ℕ} (f : (Fin m → Bool) → Bool) (ψ : Qubits (m + 1))
    (x : Fin m → Bool) (y : Bool) :
    ((oracleGate f).eval ψ).ofLp (Fin.snoc (α := fun _ ↦ Bool) x y) =
      ψ.ofLp (Fin.snoc (α := fun _ ↦ Bool) x (y ^^ f x)) := by
  let w0 : {j : Fin (m + 1) // ¬∃ i : Fin (m + 1), i = j} → Bool := fun j ↦
    False.elim (j.2 ⟨j.1, rfl⟩)
  have h1 := xorQuery_eval_apply (fun x (_ : Fin 1) ↦ f x)
    (Function.Embedding.refl (Fin (m + 1))) ψ x (fun _ ↦ y) w0
  rw [queryRegisters_refl_symm] at h1
  have hadd : (fun _ : Fin 1 ↦ y) + (fun _ : Fin 1 ↦ f x) = fun _ : Fin 1 ↦ y ^^ f x := rfl
  rw [hadd, queryRegisters_refl_symm] at h1
  exact h1

/-- Figure 2: applying `U_f` twice yields the identity on every state (`U_f U_f = I`). -/
theorem oracleGate_eval_twice {m : ℕ} (f : (Fin m → Bool) → Bool) (ψ : Qubits (m + 1)) :
    (oracleGate f).eval ((oracleGate f).eval ψ) = ψ :=
  xorQuery_eval_twice _ _ ψ

/-- Figure 2 (matrix form): the unitary matrix of `U_f` satisfies `U_f * U_f = 1` (and is a member
of `Matrix.unitaryGroup (Fin (m + 1) → Bool) ℂ` by construction). -/
theorem oracleGate_matrix_mul_self {m : ℕ} (f : (Fin m → Bool) → Bool) :
    (oracleGate f).matrix * (oracleGate f).matrix = 1 := by
  apply Subtype.ext
  ext y z
  have hket : ((oracleGate f).eval ((oracleGate f).eval (ket z))).ofLp y = (ket z).ofLp y :=
    congrArg (fun v : Qubits (m + 1) ↦ v.ofLp y) (oracleGate_eval_twice f (ket z))
  have hev : ((oracleGate f).eval ((oracleGate f).eval (ket z))).ofLp y =
      ((↑((oracleGate f).matrix * (oracleGate f).matrix) :
        Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ) *ᵥ (ket z).ofLp) y := by
    change (unitaryEquiv (oracleGate f).matrix
      (unitaryEquiv (oracleGate f).matrix (ket z))).ofLp y = _
    rw [← unitaryEquiv_mul, unitaryEquiv_apply]
  rw [hev, mulVec, dotProduct] at hket
  simp only [ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at hket
  simpa [Matrix.one_apply] using hket

/-! ### Hadamard gates and Hadamard layers on `Cslib.Quantum.Circuit` -/

/-- Single-wire embedding `Fin 1 ↪ Fin n` selecting wire `i`. -/
private def singleWire (n : ℕ) (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- A single Hadamard gate `H` placed on wire `i` of an `n`-qubit register. -/
noncomputable def hadamardOn (n : ℕ) (i : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, singleWire n i⟩

/-- Action of a single placed Hadamard gate `H` on wire `i` on an arbitrary `n`-qubit state `ψ`. -/
theorem hadamardOn_eval_apply {n : ℕ} (i : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((hadamardOn n i).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y i false) +
          ((signVal (y i) : ℝ) : ℂ) * ψ.ofLp (Function.update y i true)) := by
  classical
  simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  have hmat (x : Fin n → Bool) :
      ((hadamardOn n i).matrix : Matrix _ _ ℂ) y x =
        if ∀ j, j ≠ i → y j = x j then
          (if y i && x i then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0 := by
    have hplace : ((hadamardOn n i).matrix : Matrix _ _ ℂ) y x =
        (place (singleWire n i) Gate.hadamard : Matrix _ _ ℂ) y x := rfl
    rw [hplace, place_apply]
    have hcond : (∀ j : Fin n, (¬∃ k : Fin 1, singleWire n i k = j) → y j = x j) ↔
        (∀ j : Fin n, j ≠ i → y j = x j) := by
      constructor
      · intro h j hj
        exact h j (fun ⟨_, hk⟩ ↦ hj hk.symm)
      · intro h j hj
        exact h j (fun hji ↦ hj ⟨0, hji.symm⟩)
    by_cases h : ∀ j : Fin n, j ≠ i → y j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr h)),
        ite_eq_left_of_eq_true _ _ (eq_true h)]
      exact Gate.hadamard_apply (y ∘ singleWire n i) (x ∘ singleWire n i)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun hy ↦ h (hcond.mp hy)),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
  simp_rw [hmat]
  have hsupp : ∀ x : Fin n → Bool,
      x ∉ ({Function.update y i false, Function.update y i true} : Finset (Fin n → Bool)) →
      (if ∀ j, j ≠ i → y j = x j then
        (if y i && x i then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0) * ψ.ofLp x = 0 := by
    intro x hx
    simp only [mem_insert, mem_singleton, not_or] at hx
    have hnot : ¬∀ j, j ≠ i → y j = x j := by
      intro hall
      cases hxi : x i
      · apply hx.1
        funext j
        by_cases hj : j = i
        · subst hj; simp [hxi]
        · simp [Function.update_of_ne hj, hall j hj]
      · apply hx.2
        funext j
        by_cases hj : j = i
        · subst hj; simp [hxi]
        · simp [Function.update_of_ne hj, hall j hj]
    simp [hnot]
  rw [← Finset.sum_subset (subset_univ {Function.update y i false, Function.update y i true})
    (fun x _ hx ↦ hsupp x hx)]
  have hne : Function.update y i false ≠ Function.update y i true := by
    intro h
    have := congrFun h i
    simp at this
  rw [sum_pair hne]
  have hupd (b : Bool) : ∀ j, j ≠ i → y j = Function.update y i b j := fun j hj ↦ by
    simp [Function.update_of_ne hj]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (hupd false)),
    ite_eq_left_of_eq_true _ _ (eq_true (hupd true))]
  simp only [Function.update_self, Bool.and_false, Bool.false_eq_true, ite_false, one_mul,
    Bool.and_true]
  cases hyi : y i <;> simp [signVal] <;> ring

/-- Action of a single placed Hadamard gate on wire `i` on a basis state `|x⟩`. -/
theorem hadamardOn_eval_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (hadamardOn n i).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x i false) +
          ((signVal (x i) : ℝ) : ℂ) • ket (Function.update x i true)) := by
  ext y
  rw [hadamardOn_eval_apply]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply]
  by_cases hoff : ∀ j, j ≠ i → y j = x j
  · have hEq (b : Bool) : (Function.update y i b = x) ↔ (x i = b) := by
      constructor
      · intro h
        have := congrFun h i
        simpa using this.symm
      · intro hb
        funext j
        by_cases hj : j = i
        · subst hj; simp [hb]
        · simp [Function.update_of_ne hj, hoff j hj]
    have hEq' (b : Bool) : (y = Function.update x i b) ↔ (y i = b) := by
      constructor
      · intro h
        have := congrFun h i
        simpa using this
      · intro hb
        funext j
        by_cases hj : j = i
        · subst hj; simp [hb]
        · simp [Function.update_of_ne hj, hoff j hj]
    simp only [hEq, hEq']
    cases hxi : x i <;> cases hyi : y i <;> simp [signVal]
  · have hne1 (b : Bool) : Function.update y i b ≠ x := by
      intro h
      apply hoff
      intro j hj
      have := congrFun h j
      simpa [Function.update_of_ne hj] using this
    have hne2 (b : Bool) : y ≠ Function.update x i b := by
      intro h
      apply hoff
      intro j hj
      have := congrFun h j
      simpa [Function.update_of_ne hj] using this
    simp [hne1, hne2]

/-- A circuit applying Hadamard gates to the first `k` qubits `0, …, k - 1` of an `n`-qubit
register. -/
noncomputable def hadamardLayer (n : ℕ) : (k : ℕ) → k ≤ n → Circuit n
  | 0, _ => []
  | k + 1, hk => hadamardLayer n k (Nat.le_of_succ_le hk) ++ [hadamardOn n ⟨k, hk⟩]

/-- A 1-qubit Hadamard layer on an `n`-qubit register applies `hadamardOn n ⟨0, h⟩`. -/
theorem hadamardLayer_one_eval {n : ℕ} (h : 1 ≤ n) (ψ : Qubits n) :
    (hadamardLayer n 1 h).eval ψ = (hadamardOn n ⟨0, h⟩).eval ψ := by
  simp [hadamardLayer]

/-- Exact amplitude formula for `hadamardLayer n k hk`: applying `H` to the first `k` qubits
performs the `k`-qubit Walsh-Hadamard transform on wires `0, …, k - 1` while leaving wires
`≥ k` untouched. -/
theorem hadamardLayer_eval_apply {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((hadamardLayer n k hk).eval ψ).ofLp y =
      (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) *
        ∑ a : Fin k → Bool,
          ((signVal (a ⬝ᵥ (fun j : Fin k ↦ y ⟨j.val, by omega⟩)) : ℝ) : ℂ) *
            ψ.ofLp (fun j : Fin n ↦ if hj : j.val < k then a ⟨j.val, hj⟩ else y j) := by
  induction k generalizing y with
  | zero =>
    have hfun (a : Fin 0 → Bool) :
        (fun j : Fin n ↦ if hj : j.val < 0 then a ⟨j.val, hj⟩ else y j) = y := by
      funext j
      simp
    have hdot (u v : Fin 0 → Bool) : u ⬝ᵥ v = false := by
      simp [dotProduct, Bool.zero_eq_false]
    simp only [hadamardLayer, Circuit.eval_nil, pow_zero, Real.sqrt_one, inv_one,
      Complex.ofReal_one, one_mul, Finset.univ_unique, sum_singleton]
    rw [hdot, hfun]
    simp
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [hadamardLayer, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      hadamardOn_eval_apply, ih hk', ih hk']
    have hsqrt : (((Real.sqrt (2 ^ (k + 1)))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) := by
      rw [pow_succ, Real.sqrt_mul (by positivity), mul_inv, Complex.ofReal_mul, mul_comm]
    rw [hsqrt, mul_left_comm ((signVal (y ⟨k, hk⟩) : ℝ) : ℂ) (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ),
      ← mul_add, ← mul_assoc]
    congr 1
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.univ_bool, sum_insert, mem_singleton, Bool.true_eq_false,
      not_false_eq_true, sum_singleton, Fin.snocEquiv_apply]
    rw [add_comm, mul_sum]
    have hdot (a : Fin k → Bool) (b : Bool) :
        (Fin.snoc (α := fun _ ↦ Bool) a b) ⬝ᵥ (fun j : Fin (k + 1) ↦ y ⟨j.val, by omega⟩) =
          ((a ⬝ᵥ (fun j : Fin k ↦ y ⟨j.val, by omega⟩)) ^^ (b && y ⟨k, hk⟩)) := by
      rw [dotProduct, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      rfl
    have hupd_prefix (b : Bool) :
        (fun j : Fin k ↦ Function.update y ⟨k, hk⟩ b ⟨j.val, by omega⟩) =
          fun j : Fin k ↦ y ⟨j.val, by omega⟩ := by
      funext j
      exact Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega) _ _
    have hupd_full (a : Fin k → Bool) (b : Bool) :
        (fun j : Fin n ↦ if hj : j.val < k then a ⟨j.val, hj⟩ else Function.update y ⟨k, hk⟩ b j) =
          fun j : Fin n ↦ if hj : j.val < k + 1 then
            Fin.snoc (α := fun _ ↦ Bool) a b ⟨j.val, hj⟩
          else y j := by
      funext j
      by_cases h1 : j.val < k
      · have h2 : j.val < k + 1 := by omega
        simp only [h1, h2, dite_true]
        have hcs : (⟨j.val, h2⟩ : Fin (k + 1)) = Fin.castSucc ⟨j.val, h1⟩ := rfl
        rw [hcs, Fin.snoc_castSucc]
      · by_cases h2 : j.val = k
        · have hlt : j.val < k + 1 := by omega
          have hjeq : j = ⟨k, hk⟩ := Fin.ext h2
          have hlast : (⟨j.val, hlt⟩ : Fin (k + 1)) = Fin.last k := Fin.ext h2
          simp only [h1, hlt, dite_false, dite_true]
          rw [hlast, Fin.snoc_last, hjeq, Function.update_self]
        · have hnot : ¬j.val < k + 1 := by omega
          have hne : j ≠ ⟨k, hk⟩ := fun h ↦ h2 (congrArg Fin.val h)
          simp only [h1, hnot, dite_false, Function.update_of_ne hne]
    congr 1
    · refine sum_congr rfl fun a _ ↦ ?_
      simp only [hdot, hupd_prefix, hupd_full, Bool.true_and, signVal_xor, Complex.ofReal_mul]
      ring
    · refine sum_congr rfl fun a _ ↦ ?_
      simp only [hdot, hupd_prefix, hupd_full, Bool.false_and, Bool.xor_false]

/-- Applying `hadamardLayer (m + 1) m` equals the upstream `Cslib.Quantum.hadamardTransform` on the
first `m` qubits (leaving the `(m + 1)`-th control qubit unchanged, i.e., `H^{⊗ m} ⊗ I`). -/
theorem hadamardLayer_top_eq_hadamardTransform (m : ℕ) (ψ : Qubits (m + 1)) :
    (hadamardLayer (m + 1) m (Nat.le_succ m)).eval ψ =
      hadamardTransform (splitLastEquiv m) ψ := by
  ext y
  rw [hadamardLayer_eval_apply, hadamardTransform_apply]
  simp only [Fintype.card_fin, splitLastEquiv_apply, splitLastEquiv_symm_apply]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  have h1 : (fun j : Fin m ↦ y ⟨j.val, by omega⟩) = Fin.init y := rfl
  have h2 : (fun j : Fin (m + 1) ↦ if hj : j.val < m then a ⟨j.val, hj⟩ else y j) =
      Fin.snoc (α := fun _ ↦ Bool) a (y (Fin.last m)) := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp
    · simp [Fin.snoc_castSucc, i.isLt]
  rw [h1, h2]

/-! ### Section 4: One-step evaluation circuit `U_f (H ⊗ I) |0, 0⟩` (Figure 3) -/

/-- The Section 4 one-step evaluation circuit `U_f (H ⊗ I)` on 2 qubits (Figure 3). -/
noncomputable def oneStepCircuit (f : Bool → Bool) : Circuit 2 :=
  [hadamardOn 2 0, oracleGate (fun x : Fin 1 → Bool ↦ f (x 0))]

/-- Section 4, intermediate state `|Φ₁⟩ = (H ⊗ I) |0, 0⟩ = (|0, 0⟩ + |1, 0⟩) / √2`. -/
theorem oneStepCircuit_stage1 :
    (hadamardOn 2 0).eval (ket (pairBits false false)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (pairBits false false) + ket (pairBits true false)) := by
  rw [hadamardOn_eval_ket]
  have h0 : Function.update (pairBits false false) 0 false = pairBits false false := by
    funext i; fin_cases i <;> simp
  have h1 : Function.update (pairBits false false) 0 true = pairBits true false := by
    funext i; fin_cases i <;> simp
  simp [h0, h1, signVal_false]

/-- Section 4, final state `U_f (H ⊗ I) |0, 0⟩ = (|0, f(0)⟩ + |1, f(1)⟩) / √2` (Figure 3). -/
theorem oneStepCircuit_run (f : Bool → Bool) :
    (oneStepCircuit f).run (pairBits false false) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (pairBits false (f false)) + ket (pairBits true (f true))) := by
  rw [Circuit.run, oneStepCircuit, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil,
    oneStepCircuit_stage1, map_smul, map_add]
  have hf0 := oracleGate_eval_ket (fun x : Fin 1 → Bool ↦ f (x 0)) (fun _ ↦ false) false
  have hf1 := oracleGate_eval_ket (fun x : Fin 1 → Bool ↦ f (x 0)) (fun _ ↦ true) false
  simpa [pairBits, Bool.false_xor] using congrArg ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ·)
    (congrArg₂ (· + ·) hf0 hf1)

/-- Section 4: in the final state of the one-step circuit `U_f (H ⊗ I) |0, 0⟩`, the computational
basis branches `|0, f(0)⟩` and `|1, f(1)⟩` each carry probability `1/2`, and measuring the bottom
qubit yields bit `b` with probability `(if f false = b then 1/2 else 0) + (if f true = b then 1/2
else 0)` (in particular `1/2` for each outcome when `f` is balanced, and `1` for `f false` when `f`
is constant). -/
theorem oneStepCircuit_bottom_measureProb (f : Bool → Bool) (b : Bool) :
    measureProb ((oneStepCircuit f).run (pairBits false false))
      (univ.filter fun w : Fin 2 → Bool ↦ w 1 = b) =
      (if f false = b then (1 / 2 : ℝ) else 0) + (if f true = b then (1 / 2 : ℝ) else 0) := by
  rw [oneStepCircuit_run, measureProb]
  have hcard : univ.filter (fun w : Fin 2 → Bool ↦ w 1 = b) =
      {pairBits false b, pairBits true b} := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [fin2_eq_pairBits w, pairBits_eq_iff, pairBits_eq_iff]
    cases w 0 <;> cases w 1 <;> cases b <;> simp
  rw [hcard]
  have hne : pairBits false b ≠ pairBits true b := by
    intro h
    exact Bool.false_ne_true (by simpa using congrFun h 0)
  rw [sum_pair hne]
  have hsqrt : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hterm (x : Bool) :
      ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (pairBits false (f false)) + ket (pairBits true (f true)))).ofLp
          (pairBits x b)‖ ^ 2 =
        if f x = b then (1 / 2 : ℝ) else 0 := by
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ket_apply, pairBits_eq_iff]
    cases x <;> cases hf0 : f false <;> cases hf1 : f true <;> cases b <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, ite_true, ite_false,
        add_zero, zero_add, mul_one, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, hsqrt]
  rw [hterm false, hterm true]

/-! ### Section 5: The Deutsch-Jozsa and Deutsch quantum circuits -/

/-- The `(m + 1)`-qubit Deutsch-Jozsa quantum circuit
`(H^{⊗ m} ⊗ I) U_f H^{⊗ (m + 1)}` for `f : (Fin m → Bool) → Bool` (Section 5). -/
noncomputable def deutschJozsaCircuit {m : ℕ} (f : (Fin m → Bool) → Bool) : Circuit (m + 1) :=
  hadamardLayer (m + 1) (m + 1) le_rfl ++
    [oracleGate f] ++
    hadamardLayer (m + 1) m (Nat.le_succ m)

/-- The 2-qubit Deutsch quantum circuit `(H ⊗ I) U_f (H ⊗ H)` for `f : Bool → Bool`
(Figure 4, Section 5), defined as the `m = 1` specialization of `deutschJozsaCircuit`. -/
noncomputable def deutschCircuit (f : Bool → Bool) : Circuit 2 :=
  deutschJozsaCircuit (fun x : Fin 1 → Bool ↦ f (x 0))

/-- Decomposition of running `deutschJozsaCircuit f` into its three unitary stages. -/
theorem deutschJozsaCircuit_run_eq_stages {m : ℕ} (f : (Fin m → Bool) → Bool)
    (x : Fin (m + 1) → Bool) :
    (deutschJozsaCircuit f).run x =
      (hadamardLayer (m + 1) m (Nat.le_succ m)).eval
        ((oracleGate f).eval ((hadamardLayer (m + 1) (m + 1) le_rfl).eval (ket x))) := by
  rw [deutschJozsaCircuit, Circuit.run, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_cons, Circuit.eval_nil]

/-- Decomposition of running `deutschCircuit f` into its three unitary stages. -/
theorem deutschCircuit_run_eq_stages (f : Bool → Bool) (x : Fin 2 → Bool) :
    (deutschCircuit f).run x =
      (hadamardLayer 2 1 (by omega)).eval
        ((oracleGate (fun z : Fin 1 → Bool ↦ f (z 0))).eval
          ((hadamardLayer 2 2 le_rfl).eval (ket x))) :=
  deutschJozsaCircuit_run_eq_stages (fun z : Fin 1 → Bool ↦ f (z 0)) x

/-- Stage 1 of the Deutsch-Jozsa circuit (`|Φ₁⟩ = H^{⊗ (m + 1)} |0^m, 1⟩`): the amplitude at
`|x, y⟩` is `(-1)^y / √(2^(m + 1))`. -/
theorem deutschJozsaCircuit_stage1_apply (m : ℕ) (x : Fin m → Bool) (y : Bool) :
    ((hadamardLayer (m + 1) (m + 1) le_rfl).eval (ket (deutschJozsaInitBits m))).ofLp
      (Fin.snoc (α := fun _ ↦ Bool) x y) =
      (((Real.sqrt (2 ^ (m + 1)))⁻¹ : ℝ) : ℂ) * ((signVal y : ℝ) : ℂ) := by
  rw [hadamardLayer_eval_apply]
  have hterm (a : Fin (m + 1) → Bool) :
      (ket (deutschJozsaInitBits m)).ofLp
        (fun j : Fin (m + 1) ↦ if hj : j.val < m + 1 then a ⟨j.val, hj⟩ else
          Fin.snoc (α := fun _ ↦ Bool) x y j) =
      if a = deutschJozsaInitBits m then 1 else 0 := by
    have heq : (fun j : Fin (m + 1) ↦
        if hj : j.val < m + 1 then a ⟨j.val, hj⟩ else
          Fin.snoc (α := fun _ ↦ Bool) x y j) = a := by
      funext j
      simp [j.isLt]
    rw [heq, ket_apply]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (deutschJozsaInitBits m)]
  · simp only [ite_true, mul_one]
    congr 2
    have hdot : deutschJozsaInitBits m ⬝ᵥ
        (fun j : Fin (m + 1) ↦ Fin.snoc (α := fun _ ↦ Bool) x y ⟨j.val, by omega⟩) = y := by
      rw [dotProduct, Fin.sum_univ_castSucc]
      have hzero : ∑ i : Fin m,
          deutschJozsaInitBits m i.castSucc *
            Fin.snoc (α := fun _ ↦ Bool) x y ⟨i.castSucc.val, by omega⟩ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [deutschJozsaInitBits_castSucc]
        exact zero_mul _
      have hlast : deutschJozsaInitBits m (Fin.last m) *
          Fin.snoc (α := fun _ ↦ Bool) x y ⟨(Fin.last m).val, by omega⟩ = y := by
        have hfl : (⟨(Fin.last m).val, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
        rw [hfl, deutschJozsaInitBits_last, Fin.snoc_last]
        exact one_mul y
      rw [hzero, hlast, zero_add]
    rw [hdot]
  · intro a _ ha
    simp [ha]
  · intro h
    exact absurd (mem_univ _) h

/-- Stage 2 of the Deutsch-Jozsa circuit (`|Φ₂⟩ = U_f H^{⊗ (m + 1)} |0^m, 1⟩`): phase kickback
attaches `(-1)^{f(x)}` to each basis component `|x, y⟩`. -/
theorem deutschJozsaCircuit_stage2_apply {m : ℕ} (f : (Fin m → Bool) → Bool)
    (x : Fin m → Bool) (y : Bool) :
    ((oracleGate f).eval
      ((hadamardLayer (m + 1) (m + 1) le_rfl).eval (ket (deutschJozsaInitBits m)))).ofLp
        (Fin.snoc (α := fun _ ↦ Bool) x y) =
      (((Real.sqrt (2 ^ (m + 1)))⁻¹ : ℝ) : ℂ) *
        ((signVal (f x) : ℝ) : ℂ) * ((signVal y : ℝ) : ℂ) := by
  rw [oracleGate_eval_apply, deutschJozsaCircuit_stage1_apply, signVal_xor, Complex.ofReal_mul]
  ring

/-- Stage 3 (final state `|Φ₃⟩`) of the Deutsch-Jozsa circuit: the amplitude at `|z, y⟩` is
`((-1)^y / √2) * (2^{-m} ∑_x (-1)^{f(x) ⊕ (x · z)})`. -/
theorem deutschJozsaCircuit_run_apply {m : ℕ} (f : (Fin m → Bool) → Bool)
    (z : Fin m → Bool) (y : Bool) :
    ((deutschJozsaCircuit f).run (deutschJozsaInitBits m)).ofLp
      (Fin.snoc (α := fun _ ↦ Bool) z y) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((signVal y : ℝ) : ℂ) *
        ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) *
        ∑ x : Fin m → Bool, ((signVal (f x) : ℝ) : ℂ) * ((signVal (x ⬝ᵥ z) : ℝ) : ℂ) := by
  rw [Circuit.run, deutschJozsaCircuit, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_cons, Circuit.eval_nil, hadamardLayer_top_eq_hadamardTransform,
    hadamardTransform_apply]
  simp only [Fintype.card_fin, splitLastEquiv_apply, Fin.init_snoc, Fin.snoc_last,
    splitLastEquiv_symm_apply]
  simp_rw [deutschJozsaCircuit_stage2_apply]
  have hsqrt : (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ (m + 1)))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) := by
    rw [pow_succ, Real.sqrt_mul (by positivity), mul_inv, Complex.ofReal_mul, ← mul_assoc,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity), mul_comm]
  calc
    (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) *
        ∑ x : Fin m → Bool,
          ((signVal (x ⬝ᵥ z) : ℝ) : ℂ) *
            ((((Real.sqrt (2 ^ (m + 1)))⁻¹ : ℝ) : ℂ) *
              ((signVal (f x) : ℝ) : ℂ) * ((signVal y : ℝ) : ℂ))
      = (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ (m + 1)))⁻¹ : ℝ) : ℂ) *
          ((signVal y : ℝ) : ℂ) *
          ∑ x : Fin m → Bool, ((signVal (f x) : ℝ) : ℂ) * ((signVal (x ⬝ᵥ z) : ℝ) : ℂ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        ring
    _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((signVal y : ℝ) : ℂ) *
          ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) *
          ∑ x : Fin m → Bool, ((signVal (f x) : ℝ) : ℂ) * ((signVal (x ⬝ᵥ z) : ℝ) : ℂ) := by
        rw [hsqrt]
        ring

/-- The set of `(m + 1)`-qubit computational basis states whose top `m` qubits equal `z`. -/
def topRegisterEvent {m : ℕ} (z : Fin m → Bool) : Finset (Fin (m + 1) → Bool) :=
  univ.filter fun w ↦ Fin.init w = z

/-- Measurement probability of observing `z : Fin m → Bool` on the top `m` qubits of an
`(m + 1)`-qubit state `ψ`. -/
noncomputable def topRegisterProb {m : ℕ} (ψ : Qubits (m + 1)) (z : Fin m → Bool) : ℝ :=
  measureProb ψ (topRegisterEvent z)

/-- Express `topRegisterProb` in terms of `Cslib.Quantum.measureProb`. -/
theorem topRegisterProb_eq_measureProb {m : ℕ} (ψ : Qubits (m + 1)) (z : Fin m → Bool) :
    topRegisterProb ψ z = measureProb ψ (topRegisterEvent z) := by
  simp [topRegisterProb]

/-- The event `topRegisterEvent z` consists of the two extensions `|z, 0⟩` and `|z, 1⟩`. -/
theorem topRegisterEvent_eq_pair {m : ℕ} (z : Fin m → Bool) :
    topRegisterEvent z =
      {Fin.snoc (α := fun _ ↦ Bool) z false, Fin.snoc (α := fun _ ↦ Bool) z true} := by
  ext w
  simp only [topRegisterEvent, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro h
    cases hw : w (Fin.last m)
    · left; rw [← h, ← hw, Fin.snoc_init_self]
    · right; rw [← h, ← hw, Fin.snoc_init_self]
  · rintro (rfl | rfl) <;> simp

/-- Exact probability of measuring `0^m` on the top `m` qubits after running the Deutsch-Jozsa
circuit on `f`: `(2^{-m} ∑_x (-1)^{f(x)})^2`. -/
theorem deutschJozsaCircuit_topZeroProb {m : ℕ} (f : (Fin m → Bool) → Bool) :
    topRegisterProb ((deutschJozsaCircuit f).run (deutschJozsaInitBits m)) (fun _ ↦ false) =
      (((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool, signVal (f x)) ^ 2 := by
  rw [topRegisterProb, topRegisterEvent_eq_pair, measureProb]
  have hne : Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin m ↦ false) false ≠
      Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin m ↦ false) true := by
    intro h
    have := congrFun h (Fin.last m)
    simp at this
  rw [sum_pair hne, deutschJozsaCircuit_run_apply, deutschJozsaCircuit_run_apply]
  have hdot : ∀ x : Fin m → Bool, x ⬝ᵥ (fun _ : Fin m ↦ false) = false := fun x ↦ by
    rw [dotProduct]
    have h0 : ∑ i : Fin m, x i * false = 0 := Finset.sum_eq_zero fun i _ ↦ mul_zero (x i)
    rw [h0]
    rfl
  simp only [hdot, signVal_false, signVal_true, Complex.ofReal_one, Complex.ofReal_neg, mul_one,
    ← Complex.ofReal_sum]
  set S : ℝ := ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool, signVal (f x)
  have hterm1 :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) *
        ((∑ x : Fin m → Bool, signVal (f x) : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ * S : ℝ) : ℂ) := by
    simp only [S, Complex.ofReal_mul]
    ring
  have hterm2 :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1) * ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) *
        ((∑ x : Fin m → Bool, signVal (f x) : ℝ) : ℂ) = (((-(Real.sqrt 2)⁻¹ * S) : ℝ) : ℂ) := by
    simp only [S, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  rw [hterm1, hterm2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 : ((Real.sqrt 2)⁻¹ * S) ^ 2 = (1 / 2 : ℝ) * S ^ 2 := by rw [mul_pow, hsq]
  have h2 : (-(Real.sqrt 2)⁻¹ * S) ^ 2 = (1 / 2 : ℝ) * S ^ 2 := by
    rw [mul_pow, neg_sq, hsq]
  rw [h1, h2]
  ring

/-- Deutsch-Jozsa circuit correctness on constant inputs: measuring the top `m` qubits yields `0^m`
with certainty (probability `1`). -/
theorem deutschJozsaCircuit_topZeroProb_of_isConstant {m : ℕ} {f : (Fin m → Bool) → Bool}
    (hf : IsConstant f) :
    topRegisterProb ((deutschJozsaCircuit f).run (deutschJozsaInitBits m)) (fun _ ↦ false) = 1 := by
  rcases hf with ⟨c, hc⟩
  rw [deutschJozsaCircuit_topZeroProb]
  have hsum : ∑ x : Fin m → Bool, signVal (f x) = (2 : ℝ) ^ m * signVal c := by
    simp_rw [hc]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  rw [hsum, inv_mul_cancel_left₀ (by positivity)]
  cases c <;> simp

/-- Deutsch-Jozsa circuit correctness on balanced inputs: measuring the top `m` qubits yields `0^m`
with probability `0` (so a non-zero bitstring is observed with certainty). -/
theorem deutschJozsaCircuit_topZeroProb_of_isBalanced {m : ℕ} {f : (Fin m → Bool) → Bool}
    (hf : IsBalanced f) :
    topRegisterProb ((deutschJozsaCircuit f).run (deutschJozsaInitBits m)) (fun _ ↦ false) = 0 := by
  rw [deutschJozsaCircuit_topZeroProb, hf.sum_signVal_eq_zero]
  simp

/-- Exact bridge to upstream `Cslib.Quantum`: our gate-level Deutsch-Jozsa circuit
`deutschJozsaCircuit f` gives the exact same probability of measuring `0^m` as the upstream
phase-oracle algorithm `Cslib.Quantum.bernsteinVazirani` in
`CslibFrontier.Computability.QueryComplexity.Quantum.DeutschJozsa`. -/
theorem deutschJozsaCircuit_topZeroProb_eq_upstream {m N : ℕ}
    (e : Fin N ≃ (Fin m → Bool)) (f : (Fin m → Bool) → Bool) :
    topRegisterProb ((deutschJozsaCircuit f).run (deutschJozsaInitBits m)) (fun _ ↦ false) =
      regProb (run (bernsteinVazirani e) (bernsteinVaziraniInit e) (f ∘ e) 1) (e.symm 0) := by
  rw [deutschJozsaCircuit_topZeroProb, regProb_run_bernsteinVazirani_zero, Fintype.card_fin]
  congr 2
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-! ### Section 5 (Deutsch special case `m = 1`): Equations (2), (3), and (4) -/

/-- Section 5 (line 94): stage-1 state of the Deutsch circuit,
`|Φ₁⟩ = (|0,0⟩ - |0,1⟩ + |1,0⟩ - |1,1⟩) / 2`. -/
theorem deutschCircuit_stage1 :
    (hadamardLayer 2 2 le_rfl).eval (ket (pairBits false true)) =
      ((1 / 2 : ℂ)) •
        (ket (pairBits false false) - ket (pairBits false true) +
          ket (pairBits true false) - ket (pairBits true true)) := by
  ext w
  rw [fin2_eq_pairBits w]
  have hst := deutschJozsaCircuit_stage1_apply 1 (fun _ ↦ w 0) (w 1)
  have hsqrt : (((Real.sqrt (2 ^ 2))⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [Real.sqrt_sq (by norm_num)]
    norm_num
  have hsnoc : Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ w 0) (w 1) = pairBits (w 0) (w 1) :=
    rfl
  rw [hsnoc, deutschJozsaInitBits_one, hsqrt] at hst
  rw [hst]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, smul_eq_mul, ket_apply, pairBits_eq_iff]
  cases w 0 <;> cases w 1 <;> simp [signVal]

/-- Section 5, Equation (2): stage-2 state of the Deutsch circuit after `U_f`,
`|Φ₂⟩ = ((-1)^{f(0)}|0⟩ + (-1)^{f(1)}|1⟩)(|0⟩ - |1⟩) / 2`. -/
theorem deutschCircuit_stage2 (f : Bool → Bool) :
    (oracleGate (fun x : Fin 1 → Bool ↦ f (x 0))).eval
      ((hadamardLayer 2 2 le_rfl).eval (ket (pairBits false true))) =
      ((1 / 2 : ℂ)) •
        (((signVal (f false) : ℝ) : ℂ) •
            (ket (pairBits false false) - ket (pairBits false true)) +
          ((signVal (f true) : ℝ) : ℂ) •
            (ket (pairBits true false) - ket (pairBits true true))) := by
  ext w
  rw [fin2_eq_pairBits w]
  have hst := deutschJozsaCircuit_stage2_apply (fun x : Fin 1 → Bool ↦ f (x 0))
    (fun _ ↦ w 0) (w 1)
  have hsqrt : (((Real.sqrt (2 ^ 2))⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [Real.sqrt_sq (by norm_num)]
    norm_num
  have hsnoc : Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ w 0) (w 1) = pairBits (w 0) (w 1) :=
    rfl
  rw [hsnoc, deutschJozsaInitBits_one, hsqrt] at hst
  rw [hst]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul, ket_apply, pairBits_eq_iff]
  cases w 0 <;> cases w 1 <;> simp [signVal]

/-- Section 5, Equation (3): factored stage-2 state of the Deutsch circuit for constant vs.
balanced `f`, keeping the exact global sign `(-1)^{f(0)}`. -/
theorem deutschCircuit_stage2_cases (f : Bool → Bool) :
    (IsConstant f →
      (oracleGate (fun x : Fin 1 → Bool ↦ f (x 0))).eval
        ((hadamardLayer 2 2 le_rfl).eval (ket (pairBits false true))) =
        (((signVal (f false) : ℝ) : ℂ) * (1 / 2 : ℂ)) •
          (ket (pairBits false false) - ket (pairBits false true) +
            ket (pairBits true false) - ket (pairBits true true))) ∧
    (IsBalanced f →
      (oracleGate (fun x : Fin 1 → Bool ↦ f (x 0))).eval
        ((hadamardLayer 2 2 le_rfl).eval (ket (pairBits false true))) =
        (((signVal (f false) : ℝ) : ℂ) * (1 / 2 : ℂ)) •
          (ket (pairBits false false) - ket (pairBits false true) -
            ket (pairBits true false) + ket (pairBits true true))) := by
  constructor
  · intro hconst
    rw [isConstant_bool_iff] at hconst
    rw [deutschCircuit_stage2, ← hconst]
    ext w
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  · intro hbal
    rw [isBalanced_bool_iff] at hbal
    have hsign : signVal (f true) = -signVal (f false) := by
      cases hf0 : f false <;> cases hf1 : f true
      · exact absurd (hf0.trans hf1.symm) hbal
      · simp
      · simp
      · exact absurd (hf0.trans hf1.symm) hbal
    rw [deutschCircuit_stage2, hsign]
    ext w
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul, Complex.ofReal_neg]
    ring

/-- Section 5, Equation (4): final state `|Φ₃⟩` of the Deutsch circuit (with exact global phase
`(-1)^{f(0)}`): `(-1)^{f(0)} |f(0) ⊕ f(1)⟩ (|0⟩ - |1⟩) / √2`. -/
theorem deutschCircuit_run (f : Bool → Bool) :
    (deutschCircuit f).run (pairBits false true) =
      (((signVal (f false) : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        (ket (pairBits (f false ^^ f true) false) - ket (pairBits (f false ^^ f true) true)) := by
  ext w
  rw [fin2_eq_pairBits w]
  have hrun := deutschJozsaCircuit_run_apply (fun x : Fin 1 → Bool ↦ f (x 0))
    (fun _ ↦ w 0) (w 1)
  have hsnoc : Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ w 0) (w 1) = pairBits (w 0) (w 1) :=
    rfl
  rw [hsnoc, deutschJozsaInitBits_one] at hrun
  change ((deutschJozsaCircuit (fun x : Fin 1 → Bool ↦ f (x 0))).run
    (pairBits false true)).ofLp (pairBits (w 0) (w 1)) = _
  rw [hrun]
  have hsum : ∑ x : Fin 1 → Bool,
      ((signVal (f (x 0)) : ℝ) : ℂ) * ((signVal (x ⬝ᵥ fun _ ↦ w 0) : ℝ) : ℂ) =
      ((signVal (f false) : ℝ) : ℂ) +
        ((signVal (f true) : ℝ) : ℂ) * ((signVal (w 0) : ℝ) : ℂ) := by
    have heq : (univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
      ext x
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      cases hx : x 0
      · left; funext i; fin_cases i; exact hx
      · right; funext i; fin_cases i; exact hx
    rw [heq, sum_pair (by intro h; exact Bool.false_ne_true (congrFun h 0))]
    have hmul0 (b : Bool) : (false : Bool) * b = false := zero_mul b
    have hmul1 (b : Bool) : (true : Bool) * b = b := one_mul b
    simp [dotProduct, hmul0, hmul1]
  rw [hsum]
  simp only [pow_one, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    ket_apply, pairBits_eq_iff]
  cases hf0 : f false <;> cases hf1 : f true <;> cases hw0 : w 0 <;> cases hw1 : w 1 <;>
    simp [signVal] <;> ring

/-- Section 5: measuring the top qubit after running `deutschCircuit f` yields `0` (`false`) with
probability `1` if `f` is constant, and `1` (`true`) with probability `1` if `f` is balanced. -/
theorem deutschCircuit_measure_top (f : Bool → Bool) :
    (IsConstant f →
      topRegisterProb ((deutschCircuit f).run (pairBits false true)) (fun _ ↦ false) = 1) ∧
    (IsBalanced f →
      topRegisterProb ((deutschCircuit f).run (pairBits false true)) (fun _ ↦ true) = 1) := by
  constructor
  · intro hconst
    exact deutschJozsaCircuit_topZeroProb_of_isConstant ((isConstant_fin1_iff f).mpr hconst)
  · intro hbal
    have h0 : topRegisterProb ((deutschCircuit f).run (pairBits false true)) (fun _ ↦ false) = 0 :=
      deutschJozsaCircuit_topZeroProb_of_isBalanced ((isBalanced_fin1_iff f).mpr hbal)
    have hcompl : topRegisterEvent (fun _ : Fin 1 ↦ true) =
        (topRegisterEvent (fun _ : Fin 1 ↦ false))ᶜ := by
      ext w
      simp only [topRegisterEvent, mem_filter, mem_univ, true_and, mem_compl]
      constructor
      · intro h h'
        have := congrFun (h.symm.trans h') 0
        exact Bool.false_ne_true this.symm
      · intro h
        funext i
        fin_cases i
        cases hw : w 0
        · exfalso; apply h; funext j; fin_cases j; simpa [Fin.init] using hw
        · simpa [Fin.init] using hw
    rw [topRegisterProb, hcompl, measureProb_compl]
    change ‖(deutschCircuit f).run (pairBits false true)‖ ^ 2 -
      topRegisterProb ((deutschCircuit f).run (pairBits false true)) (fun _ ↦ false) = 1
    rw [Circuit.norm_run, h0]
    norm_num

end Papers.arxiv_2101_02203
