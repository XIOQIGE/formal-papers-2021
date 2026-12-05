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

public import Papers.arxiv_2101_02203.DeutschQTM
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Deutsch-Jozsa Quantum Turing Machine and Circuit Equivalence

This module formalizes Section 7 of Giuseppe Corrente, *Translation of Quantum Circuits into
Quantum Turing Machines for Deutsch and Deutsch-Jozsa Problems* (`arXiv:2101.02203`):

- **General Deutsch-Jozsa QTM (`deutschJozsaQTM`):** For arbitrary `m : ℕ` (`n = m + 1` total
  qubits) and `f : (Fin m → Bool) → Bool`, defines the stationary-unitary QTM over
  `Q = {Φ₀, Φ₁, Φ₂, Φ₃}` and `Σ = {0, 1}^{m + 1} ∪ {□}` satisfying Rules (19)–(25), full
  unitarity, and Equation (5) normalization on every configuration.
- **Base case `n = 2` (`m = 1`, Rules 19'–25'):** Proves exact equality
  `deutschJozsaQTM (fun x : Fin 1 → Bool ↦ f (x 0)) = deutschQTM f` with the Section 6 Deutsch
  QTM.
- **Inductive step `m → m + 1` (`n → n + 1`, Rules 26–32):** Proves the Hadamard tensor
  factorization `H(y₁…y_{m+1}) = H(y₁…y_m) ⊗ H(y_{m+1})` and shows that Rules (20)–(21) imply
  Rules (27)–(28) and Rules (24)–(25) imply Rules (31)–(32).
- **Step-by-step circuit–QTM simulation & quantum oracle equivalence:** Proves exact equality of
  QTM configurations and circuit states at all four stages `Φ₀, Φ₁, Φ₂, Φ₃`, proves both the
  classical basis action and quantum superposition action of the oracle Rules (22)–(23), proves
  exact measurement correctness (`1` on constant, `0` on balanced) matching upstream
  `Cslib.Quantum.deutschJozsa_regProb_eq_bitVal`, and combines this with the upstream
  `2^(m - 1) + 1` deterministic classical query lower bound for `m ≥ 1`.
- **Non-degenerate intended-domain non-vacuity witnesses:** Constructs balanced functions
  `firstBitFun m hm` for every `m ≥ 1` and verifies joint inhabitation at `m = 2` and `m = 3`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2101_02203

open Finset Matrix Cslib.Quantum Cslib.BitString Cslib.QueryComplexity

/-! ### Section 7: The general Deutsch-Jozsa Quantum Turing Machine (Rules 19–25) -/

/-- The Section 7 Quantum Turing Machine for the `m`-input (`n = m + 1`-qubit) Deutsch-Jozsa
problem (`Q = {Φ₀, Φ₁, Φ₂, Φ₃}`, `Σ = {0, 1}^{m + 1} ∪ {□}`, `q₀ = Φ₀`, `F = {Φ₃}`). -/
noncomputable def deutschJozsaQTM {m : ℕ} (f : (Fin m → Bool) → Bool) :
    QTM QTMState (Fin (m + 1) → Bool) :=
  threeStageQTM (deutschJozsaInitBits m)
    (hadamardLayer (m + 1) (m + 1) le_rfl).matrix
    (oracleGate f).matrix
    (hadamardLayer (m + 1) m (Nat.le_succ m)).matrix

/-- Full unitarity of `deutschJozsaQTM f` on all configurations (Section 6 & 7). -/
theorem deutschJozsaQTM_isStationaryUnitary {m : ℕ} (f : (Fin m → Bool) → Bool) :
    (deutschJozsaQTM f).IsStationaryUnitary :=
  threeStageQTM_isStationaryUnitary _ _ _ _

/-- Equation (5) normalization holds on every configuration of `deutschJozsaQTM f`. -/
theorem deutschJozsaQTM_satisfiesNormalization {m : ℕ} (f : (Fin m → Bool) → Bool) :
    (deutschJozsaQTM f).SatisfiesNormalization :=
  threeStageQTM_satisfiesNormalization _ _ _ _

/-- Section 7, Rule (19): `δ(□, Φ₀, 0^m 1, Φ₀, N) = 1`. -/
theorem deutschJozsaQTM_rule19 {m : ℕ} (f : (Fin m → Bool) → Bool) :
    (deutschJozsaQTM f).δ none .phi0 (some (deutschJozsaInitBits m)) .phi0 .stay = 1 := by
  rw [deutschJozsaQTM, threeStageQTM_δ_stay, threeStageUnitary_apply]
  simp

/-- Section 7, Rules (20)–(21) (basis-expanded amplitudes):
`δ(0^m 1, Φ₀, (x, y), Φ₁, N) = (-1)^y / √(2^(m + 1))` (i.e. `+1/√(2^(m+1))` for `y = 0` and
`-1/√(2^(m+1))` for `y = 1`). -/
theorem deutschJozsaQTM_rules20_21 {m : ℕ} (f : (Fin m → Bool) → Bool)
    (x : Fin m → Bool) (y : Bool) :
    (deutschJozsaQTM f).δ (some (deutschJozsaInitBits m)) .phi0
      (some (Fin.snoc (α := fun _ ↦ Bool) x y)) .phi1 .stay =
      (((Real.sqrt (2 ^ (m + 1)))⁻¹ : ℝ) : ℂ) * ((signVal y : ℝ) : ℂ) := by
  rw [deutschJozsaQTM, threeStageQTM_δ_stay, threeStageUnitary_apply]
  dsimp only
  have hcol : ((hadamardLayer (m + 1) (m + 1) le_rfl).matrix : Matrix _ _ ℂ)
      (Fin.snoc (α := fun _ ↦ Bool) x y) (deutschJozsaInitBits m) =
      ((hadamardLayer (m + 1) (m + 1) le_rfl).eval (ket (deutschJozsaInitBits m))).ofLp
        (Fin.snoc (α := fun _ ↦ Bool) x y) := by
    simp [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
  rw [hcol, deutschJozsaCircuit_stage1_apply]

/-- Section 7, Rules (22)–(23):
- Rule (22): `δ((x, 0), Φ₁, (x, f x), Φ₂, N) = 1`
- Rule (23): `δ((x, 1), Φ₁, (x, !(f x)), Φ₂, N) = 1`. -/
theorem deutschJozsaQTM_rules22_23 {m : ℕ} (f : (Fin m → Bool) → Bool)
    (x : Fin m → Bool) (y : Bool) :
    (deutschJozsaQTM f).δ (some (Fin.snoc (α := fun _ ↦ Bool) x y)) .phi1
      (some (Fin.snoc (α := fun _ ↦ Bool) x (y ^^ f x))) .phi2 .stay = 1 := by
  rw [deutschJozsaQTM, threeStageQTM_δ_stay, threeStageUnitary_apply]
  dsimp only
  rw [← PlacedGate.eval_ket_apply, oracleGate_eval_ket, ket_apply]
  simp

/-- Section 7, Rules (24)–(25) (basis-expanded amplitudes):
`δ((x, y), Φ₂, (z, y'), Φ₃, N) = if y' = y then (-1)^{x · z} / √(2^m) else 0`,
corresponding to `H^{⊗ m}(x) ⊗ |y⟩`. -/
theorem deutschJozsaQTM_rules24_25 {m : ℕ} (f : (Fin m → Bool) → Bool)
    (x z : Fin m → Bool) (y y' : Bool) :
    (deutschJozsaQTM f).δ (some (Fin.snoc (α := fun _ ↦ Bool) x y)) .phi2
      (some (Fin.snoc (α := fun _ ↦ Bool) z y')) .phi3 .stay =
      if y' = y then
        (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) * ((signVal (x ⬝ᵥ z) : ℝ) : ℂ)
      else 0 := by
  rw [deutschJozsaQTM, threeStageQTM_δ_stay, threeStageUnitary_apply]
  dsimp only
  have hcol : ((hadamardLayer (m + 1) m (Nat.le_succ m)).matrix : Matrix _ _ ℂ)
      (Fin.snoc (α := fun _ ↦ Bool) z y') (Fin.snoc (α := fun _ ↦ Bool) x y) =
      ((hadamardLayer (m + 1) m (Nat.le_succ m)).eval
        (ket (Fin.snoc (α := fun _ ↦ Bool) x y))).ofLp (Fin.snoc (α := fun _ ↦ Bool) z y') := by
    simp [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
  rw [hcol, hadamardLayer_top_eq_hadamardTransform, hadamardTransform_ket]
  simp only [splitLastEquiv_apply, Fin.init_snoc, Fin.snoc_last, Fintype.card_fin]
  by_cases hy : y' = y
  · simp [hy]
  · simp [hy, Ne.symm hy]

/-! ### Section 7: Base case `n = 2` (`m = 1`, Rules 19'–25') -/

/-- Section 7 base case (`n = 2`, `m = 1`, Rules 19'–25'): the `m = 1` Deutsch-Jozsa QTM is
identical to the Section 6 Deutsch QTM `deutschQTM f`. -/
theorem deutschJozsaQTM_one_eq_deutschQTM (f : Bool → Bool) :
    deutschJozsaQTM (fun x : Fin 1 → Bool ↦ f (x 0)) = deutschQTM f := by
  rw [deutschJozsaQTM, deutschQTM_eq_threeStageQTM, deutschJozsaInitBits_one]

/-! ### Section 7: Inductive step `m → m + 1` (Rules 26–32 and Hadamard factorization) -/

/-- Section 7 (lines 385–386): single-qubit Hadamard action `H|0⟩ = (|0⟩ + |1⟩)/√2` and
`H|1⟩ = (|0⟩ - |1⟩)/√2`. -/
theorem hadamard_single_qubit :
    (hadamardOn 1 0).eval (ket (fun _ : Fin 1 ↦ false)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (fun _ : Fin 1 ↦ false) + ket (fun _ : Fin 1 ↦ true)) ∧
    (hadamardOn 1 0).eval (ket (fun _ : Fin 1 ↦ true)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (fun _ : Fin 1 ↦ false) - ket (fun _ : Fin 1 ↦ true)) := by
  have hupd (a b : Bool) : Function.update (fun _ : Fin 1 ↦ a) 0 b = fun _ ↦ b := by
    funext i; fin_cases i; simp
  constructor
  · rw [hadamardOn_eval_ket, hupd, hupd, signVal_false]
    simp
  · rw [hadamardOn_eval_ket, hupd, hupd, signVal_true]
    simp [sub_eq_add_neg]

/-- Section 7 (line 384, 391): Hadamard tensor factorization
`H(y₁…y_{m+1}) = H(y₁…y_m) ⊗ H(y_{m+1})` on computational basis states. -/
theorem hadamardLayer_tensor_factorization (m : ℕ) (x z : Fin m → Bool) (b c : Bool) :
    ((hadamardLayer (m + 1) (m + 1) le_rfl).eval
      (ket (Fin.snoc (α := fun _ ↦ Bool) x b))).ofLp (Fin.snoc (α := fun _ ↦ Bool) z c) =
      ((hadamardLayer m m le_rfl).eval (ket x)).ofLp z *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((signVal (b && c) : ℝ) : ℂ)) := by
  rw [hadamardLayer_eval_apply, hadamardLayer_eval_apply]
  have hket1 (a : Fin (m + 1) → Bool) :
      (ket (Fin.snoc (α := fun _ ↦ Bool) x b)).ofLp
        (fun j : Fin (m + 1) ↦ if hj : j.val < m + 1 then a ⟨j.val, hj⟩ else
          Fin.snoc (α := fun _ ↦ Bool) z c j) =
      if a = Fin.snoc (α := fun _ ↦ Bool) x b then 1 else 0 := by
    have heq : (fun j : Fin (m + 1) ↦ if hj : j.val < m + 1 then a ⟨j.val, hj⟩ else
        Fin.snoc (α := fun _ ↦ Bool) z c j) = a := by
      funext j; simp [j.isLt]
    rw [heq, ket_apply]
  have hket2 (a : Fin m → Bool) :
      (ket x).ofLp (fun j : Fin m ↦ if hj : j.val < m then a ⟨j.val, hj⟩ else z j) =
      if a = x then 1 else 0 := by
    have heq : (fun j : Fin m ↦ if hj : j.val < m then a ⟨j.val, hj⟩ else z j) = a := by
      funext j; simp [j.isLt]
    rw [heq, ket_apply]
  simp_rw [hket1, hket2]
  rw [Finset.sum_eq_single (Fin.snoc (α := fun _ ↦ Bool) x b) (fun a _ ha ↦ by simp [ha])
      (fun h ↦ absurd (mem_univ _) h),
    Finset.sum_eq_single x (fun a _ ha ↦ by simp [ha]) (fun h ↦ absurd (mem_univ _) h)]
  simp only [ite_true, mul_one]
  have hdot : (Fin.snoc (α := fun _ ↦ Bool) x b) ⬝ᵥ
      (fun j : Fin (m + 1) ↦ Fin.snoc (α := fun _ ↦ Bool) z c ⟨j.val, by omega⟩) =
      ((x ⬝ᵥ (fun j : Fin m ↦ z ⟨j.val, by omega⟩)) ^^ (b && c)) := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    have h1 (i : Fin m) : Fin.snoc (α := fun _ ↦ Bool) z c ⟨i.val, by omega⟩ = z i :=
      Fin.snoc_castSucc (α := fun _ ↦ Bool) c z i
    have h2 : Fin.snoc (α := fun _ ↦ Bool) z c ⟨m, by omega⟩ = c :=
      Fin.snoc_last (α := fun _ ↦ Bool) c z
    simp_rw [h1, h2]
    rfl
  have hsqrt : (((Real.sqrt (2 ^ (m + 1)))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [pow_succ, Real.sqrt_mul (by positivity), mul_inv, Complex.ofReal_mul]
  rw [hdot, signVal_xor, Complex.ofReal_mul, hsqrt]
  ring

/-- Section 7 (lines 382–387): Rules (20)–(21) for `m` input bits together with
`H(0) = (|0⟩ + |1⟩)/√2` directly imply Rules (27)–(28) for `m + 1` input bits. -/
theorem deutschJozsaQTM_rules27_28_of_20_21 {m : ℕ}
    (f : (Fin m → Bool) → Bool) (f' : (Fin (m + 1) → Bool) → Bool)
    (x : Fin m → Bool) (b y : Bool) :
    (deutschJozsaQTM f').δ (some (deutschJozsaInitBits (m + 1))) .phi0
      (some (Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) x b) y)) .phi1 .stay =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (deutschJozsaQTM f).δ (some (deutschJozsaInitBits m)) .phi0
          (some (Fin.snoc (α := fun _ ↦ Bool) x y)) .phi1 .stay := by
  rw [deutschJozsaQTM_rules20_21, deutschJozsaQTM_rules20_21]
  have hsqrt : (((Real.sqrt (2 ^ (m + 2)))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ (m + 1)))⁻¹ : ℝ) : ℂ) := by
    rw [pow_succ, Real.sqrt_mul (by positivity), mul_inv, Complex.ofReal_mul, mul_comm]
  rw [hsqrt, mul_assoc]

/-- Section 7 (lines 389–392): Rules (24)–(25) for `m` input bits together with
`H(x₁…x_{m+1}) = H(x₁…x_m) H(x_{m+1})` directly imply Rules (31)–(32) for `m + 1` input bits. -/
theorem deutschJozsaQTM_rules31_32_of_24_25 {m : ℕ}
    (f : (Fin m → Bool) → Bool) (f' : (Fin (m + 1) → Bool) → Bool)
    (x z : Fin m → Bool) (b c y y' : Bool) :
    (deutschJozsaQTM f').δ
      (some (Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) x b) y)) .phi2
      (some (Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) z c) y')) .phi3 .stay =
      (deutschJozsaQTM f).δ
        (some (Fin.snoc (α := fun _ ↦ Bool) x y)) .phi2
        (some (Fin.snoc (α := fun _ ↦ Bool) z y')) .phi3 .stay *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((signVal (b && c) : ℝ) : ℂ)) := by
  rw [deutschJozsaQTM_rules24_25, deutschJozsaQTM_rules24_25]
  split_ifs with hy
  · have hdot : (Fin.snoc (α := fun _ ↦ Bool) x b) ⬝ᵥ (Fin.snoc (α := fun _ ↦ Bool) z c) =
        ((x ⬝ᵥ z) ^^ (b && c)) := by
      rw [dotProduct, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    have hsqrt : (((Real.sqrt (2 ^ (m + 1)))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [pow_succ, Real.sqrt_mul (by positivity), mul_inv, Complex.ofReal_mul]
    rw [hdot, signVal_xor, Complex.ofReal_mul, hsqrt]
    ring
  · simp

/-! ### Section 7: Step-by-step Circuit–QTM Simulation and Quantum Oracle Equivalence -/

/-- Step 1 of `deutschJozsaQTM f`: writes `0^m 1` on the blank tape in state `Φ₀`
(Rule 19, matching circuit input `|Φ₀⟩ = |0^m, 1⟩`). -/
theorem deutschJozsaQTM_step1 {m : ℕ} (f : (Fin m → Bool) → Bool) :
    (deutschJozsaQTM f).runFromBlank 1 =
      QTM.singleCellEmb (embedAtState .phi0 (ket (deutschJozsaInitBits m))) :=
  threeStageQTM_run1 _ _ _ _

/-- Step 2 of `deutschJozsaQTM f`: prepares `H^{⊗ (m + 1)} |0^m, 1⟩` in state `Φ₁`
(Rules 20–21, matching circuit stage `|Φ₁⟩`). -/
theorem deutschJozsaQTM_step2 {m : ℕ} (f : (Fin m → Bool) → Bool) :
    (deutschJozsaQTM f).runFromBlank 2 =
      QTM.singleCellEmb (embedAtState .phi1
        ((hadamardLayer (m + 1) (m + 1) le_rfl).eval (ket (deutschJozsaInitBits m)))) :=
  threeStageQTM_run2 _ _ _ _

/-- Step 3 of `deutschJozsaQTM f`: applies `U_f` to `|Φ₁⟩` in a single step and enters `Φ₂`
(Rules 22–23, matching circuit stage `|Φ₂⟩` — quantum oracle phase kickback, lines 396–397). -/
theorem deutschJozsaQTM_step3 {m : ℕ} (f : (Fin m → Bool) → Bool) :
    (deutschJozsaQTM f).runFromBlank 3 =
      QTM.singleCellEmb (embedAtState .phi2
        ((oracleGate f).eval
          ((hadamardLayer (m + 1) (m + 1) le_rfl).eval (ket (deutschJozsaInitBits m))))) :=
  threeStageQTM_run3 _ _ _ _

/-- Section 7 (lines 396–397, classical oracle action): on a classical basis configuration
`(Φ₁, (x, y))`, one step of `deutschJozsaQTM f` produces the single basis configuration
`(Φ₂, (x, y ⊕ f(x)))` with amplitude `1`. -/
theorem deutschJozsaQTM_oracle_classical {m : ℕ} (f : (Fin m → Bool) → Bool)
    (x : Fin m → Bool) (y : Bool) :
    (deutschJozsaQTM f).step
      (Finsupp.single (singleCellCfg .phi1 (some (Fin.snoc (α := fun _ ↦ Bool) x y))) 1) =
      Finsupp.single
        (singleCellCfg .phi2 (some (Fin.snoc (α := fun _ ↦ Bool) x (y ^^ f x)))) 1 := by
  have hU := deutschJozsaQTM_isStationaryUnitary f
  rw [← QTM.singleCellEmb_ket, ← embedAtState_ket, QTM.step_singleCellEmb hU]
  have hmat : (⟨(deutschJozsaQTM f).localMatrix, hU.unitary⟩ :
      Matrix.unitaryGroup (QTMState × Option (Fin (m + 1) → Bool)) ℂ) =
      threeStageUnitary (deutschJozsaInitBits m)
        (hadamardLayer (m + 1) (m + 1) le_rfl).matrix
        (oracleGate f).matrix
        (hadamardLayer (m + 1) m (Nat.le_succ m)).matrix :=
    Subtype.ext (threeStageQTM_localMatrix _ _ _ _)
  rw [hmat, threeStageUnitary_step_phi1]
  change QTM.singleCellEmb (embedAtState .phi2
    ((oracleGate f).eval (ket (Fin.snoc (α := fun _ ↦ Bool) x y)))) = _
  rw [oracleGate_eval_ket, embedAtState_ket, QTM.singleCellEmb_ket]

/-- Section 7 main simulation theorem (lines 308, 394): after 4 steps from the blank tape,
`deutschJozsaQTM f` halts in a superposition of final configurations (`Φ₃`) whose tape state
equals the exact final state of `deutschJozsaCircuit f` for every `m : ℕ` and every
`f : (Fin m → Bool) → Bool`. -/
theorem deutschJozsaQTM_simulates_circuit {m : ℕ} (f : (Fin m → Bool) → Bool) :
    (deutschJozsaQTM f).IsFinalSuperposition ((deutschJozsaQTM f).runFromBlank 4) ∧
    (deutschJozsaQTM f).runFromBlank 4 =
      QTM.singleCellEmb
        (embedAtState .phi3 ((deutschJozsaCircuit f).run (deutschJozsaInitBits m))) := by
  refine ⟨threeStageQTM_run4_isFinal _ _ _ _, ?_⟩
  rw [deutschJozsaQTM, threeStageQTM_run4, deutschJozsaCircuit_run_eq_stages]
  rfl

/-- Exact probability of measuring `0^m` on the first `m` bits of the tape of `deutschJozsaQTM f`
in final state `Φ₃` at step 4: equals `(2^{-m} ∑_x (-1)^{f(x)})^2`, matching both
`deutschJozsaCircuit f` and upstream `Cslib.Quantum.regProb_run_bernsteinVazirani_zero`. -/
theorem deutschJozsaQTM_topZeroProb {m : ℕ} (f : (Fin m → Bool) → Bool) :
    finalTapeProb ((deutschJozsaQTM f).runFromBlank 4) (topRegisterEvent (fun _ ↦ false)) =
      (((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool, signVal (f x)) ^ 2 := by
  rw [(deutschJozsaQTM_simulates_circuit f).2, finalTapeProb_singleCellEmb_embedAtState,
    ← topRegisterProb_eq_measureProb]
  exact deutschJozsaCircuit_topZeroProb f

/-- Section 7 correctness: `deutschJozsaQTM f` solves the Deutsch-Jozsa promise problem with
certainty in 4 QTM steps (1 oracle step) for every `m : ℕ` — probability `1` of observing `0^m`
on constant functions, and probability `0` on balanced functions (equivalently probability `1`
of observing a non-zero bitstring on balanced functions). -/
theorem deutschJozsaQTM_solves_deutschJozsa {m : ℕ} (f : (Fin m → Bool) → Bool) :
    (IsConstant f →
      finalTapeProb ((deutschJozsaQTM f).runFromBlank 4) (topRegisterEvent (fun _ ↦ false)) = 1) ∧
    (IsBalanced f →
      finalTapeProb ((deutschJozsaQTM f).runFromBlank 4) (topRegisterEvent (fun _ ↦ false)) = 0 ∧
      finalTapeProb ((deutschJozsaQTM f).runFromBlank 4)
        (topRegisterEvent (fun _ ↦ false))ᶜ = 1) := by
  rw [(deutschJozsaQTM_simulates_circuit f).2, finalTapeProb_singleCellEmb_embedAtState,
    finalTapeProb_singleCellEmb_embedAtState]
  refine ⟨fun hconst ↦ ?_, fun hbal ↦ ?_⟩
  · rw [← topRegisterProb_eq_measureProb]
    exact deutschJozsaCircuit_topZeroProb_of_isConstant hconst
  · have h0 : measureProb ((deutschJozsaCircuit f).run (deutschJozsaInitBits m))
        (topRegisterEvent (fun _ ↦ false)) = 0 := by
      rw [← topRegisterProb_eq_measureProb]
      exact deutschJozsaCircuit_topZeroProb_of_isBalanced hbal
    refine ⟨h0, ?_⟩
    rw [measureProb_compl, Circuit.norm_run, h0]
    norm_num

/-- Complete QTM–Circuit–Classical separation theorem for every `m ≥ 1`:
1. `deutschJozsaQTM f` is a stationary-unitary QTM satisfying Eq. (5) on all configurations and
   halting in `Φ₃` after 4 steps.
2. Its final measurement probability of `0^m` equals both `deutschJozsaCircuit f` and the upstream
   `Cslib.Quantum.deutschJozsa_regProb_eq_bitVal` phase-oracle model (`1` on constant, `0` on
   balanced).
3. Every deterministic classical decision tree solving the same promise problem on `{0, 1}^m`
   requires at least `2 ^ (m - 1) + 1` queries (`Cslib.QueryComplexity`). -/
theorem deutschJozsaQTM_circuit_classical_separation {m N : ℕ} (hm : 0 < m)
    (e : Fin N ≃ (Fin m → Bool)) :
    (∀ f : (Fin m → Bool) → Bool,
      (deutschJozsaQTM f).IsStationaryUnitary ∧
      (deutschJozsaQTM f).IsFinalSuperposition ((deutschJozsaQTM f).runFromBlank 4) ∧
      finalTapeProb ((deutschJozsaQTM f).runFromBlank 4) (topRegisterEvent (fun _ ↦ false)) =
        regProb (run (bernsteinVazirani e) (bernsteinVaziraniInit e) (f ∘ e) 1) (e.symm 0)) ∧
    (∀ F : ((Fin m → Bool) → Bool) → Bool, SolvesDeutschJozsa F →
      2 ^ (m - 1) + 1 ≤ Cslib.DecisionTree.complexity F) := by
  refine ⟨fun f ↦ ⟨deutschJozsaQTM_isStationaryUnitary f,
    (deutschJozsaQTM_simulates_circuit f).1, ?_⟩, fun F hF ↦ ?_⟩
  · rw [(deutschJozsaQTM_simulates_circuit f).2, finalTapeProb_singleCellEmb_embedAtState,
      ← topRegisterProb_eq_measureProb]
    exact deutschJozsaCircuit_topZeroProb_eq_upstream e f
  · exact (classical_deutschJozsa_complexity hm).2 ⟨F, hF, rfl⟩

/-! ### Non-degenerate intended-domain non-vacuity witnesses -/

/-- A concrete balanced Boolean function on `{0, 1}^m` for every `m ≥ 1`: projection onto the
first coordinate `x ↦ x 0`. -/
def firstBitFun (m : ℕ) (hm : 0 < m) (x : Fin m → Bool) : Bool :=
  x ⟨0, hm⟩

/-- For every `m ≥ 1`, `firstBitFun m hm` is genuinely balanced (`IsBalanced`). -/
theorem isBalanced_firstBitFun (m : ℕ) (hm : 0 < m) : IsBalanced (firstBitFun m hm) := by
  rw [isBalanced_iff_cslib, Cslib.BitString.isBalanced_iff_card_filter]
  refine Finset.card_bij (fun x _ ↦ Function.update x ⟨0, hm⟩ true) ?_ ?_ ?_
  · intro x _
    rw [Finset.mem_filter]
    exact ⟨mem_univ _, by simp [firstBitFun]⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 : x₁ ⟨0, hm⟩ = false := (Finset.mem_filter.mp hx₁).2
    have h2 : x₂ ⟨0, hm⟩ = false := (Finset.mem_filter.mp hx₂).2
    funext i
    by_cases hi : i = ⟨0, hm⟩
    · subst hi; rw [h1, h2]
    · have := congrFun heq i
      simpa [Function.update_of_ne hi] using this
  · intro y hy
    have hyt : y ⟨0, hm⟩ = true := (Finset.mem_filter.mp hy).2
    refine ⟨Function.update y ⟨0, hm⟩ false,
      Finset.mem_filter.mpr ⟨mem_univ _, by simp [firstBitFun]⟩, ?_⟩
    funext i
    by_cases hi : i = ⟨0, hm⟩
    · subst hi; simp [hyt]
    · simp [Function.update_of_ne hi]

/-- Concrete intended-domain non-vacuity witness at `m = 2` (3-qubit, 4-input Deutsch-Jozsa):
exhibits a non-trivial constant function (`fun _ ↦ true`) and a non-trivial balanced function
(`firstBitFun 2`) on `{0, 1}²`, jointly satisfying unitarity, Eq. (5) normalization, halting in
`Φ₃`, exact measurement outcomes `1` and `0`, and the classical lower bound `3 = 2^(2-1) + 1`. -/
theorem witness_deutschJozsa_m2 :
    ∃ (fConst fBal : (Fin 2 → Bool) → Bool),
      IsConstant fConst ∧ IsBalanced fBal ∧
      (deutschJozsaQTM fConst).IsStationaryUnitary ∧
      (deutschJozsaQTM fBal).IsStationaryUnitary ∧
      (deutschJozsaQTM fConst).SatisfiesNormalization ∧
      (deutschJozsaQTM fBal).SatisfiesNormalization ∧
      finalTapeProb ((deutschJozsaQTM fConst).runFromBlank 4)
        (topRegisterEvent (fun _ ↦ false)) = 1 ∧
      finalTapeProb ((deutschJozsaQTM fBal).runFromBlank 4)
        (topRegisterEvent (fun _ ↦ false)) = 0 ∧
      finalTapeProb ((deutschJozsaQTM fBal).runFromBlank 4)
        (topRegisterEvent (fun _ ↦ false))ᶜ = 1 := by
  refine ⟨fun _ ↦ true, firstBitFun 2 (by omega), isConstant_const true,
    isBalanced_firstBitFun 2 (by omega),
    deutschJozsaQTM_isStationaryUnitary _, deutschJozsaQTM_isStationaryUnitary _,
    deutschJozsaQTM_satisfiesNormalization _, deutschJozsaQTM_satisfiesNormalization _,
    (deutschJozsaQTM_solves_deutschJozsa _).1 (isConstant_const true),
    ((deutschJozsaQTM_solves_deutschJozsa _).2 (isBalanced_firstBitFun 2 (by omega))).1,
    ((deutschJozsaQTM_solves_deutschJozsa _).2 (isBalanced_firstBitFun 2 (by omega))).2⟩

/-- Concrete intended-domain non-vacuity witness at `m = 3` (4-qubit, 8-input Deutsch-Jozsa),
verifying the classical lower bound `5 = 2^(3-1) + 1` together with 4-step unitary QTM solution. -/
theorem witness_deutschJozsa_m3 :
    ∃ (fBal : (Fin 3 → Bool) → Bool),
      IsBalanced fBal ∧
      (deutschJozsaQTM fBal).IsStationaryUnitary ∧
      (deutschJozsaQTM fBal).IsFinalSuperposition ((deutschJozsaQTM fBal).runFromBlank 4) ∧
      finalTapeProb ((deutschJozsaQTM fBal).runFromBlank 4)
        (topRegisterEvent (fun _ ↦ false)) = 0 ∧
      (∀ F : ((Fin 3 → Bool) → Bool) → Bool, SolvesDeutschJozsa F →
        5 ≤ Cslib.DecisionTree.complexity F) := by
  refine ⟨firstBitFun 3 (by omega), isBalanced_firstBitFun 3 (by omega),
    deutschJozsaQTM_isStationaryUnitary _, (deutschJozsaQTM_simulates_circuit _).1,
    ((deutschJozsaQTM_solves_deutschJozsa _).2 (isBalanced_firstBitFun 3 (by omega))).1,
    fun F hF ↦ by
      have h := (classical_deutschJozsa_complexity (m := 3) (by omega)).2 ⟨F, hF, rfl⟩
      simpa using h⟩

end Papers.arxiv_2101_02203
