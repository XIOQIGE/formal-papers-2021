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

public import Papers.arxiv_2101_02203.DeutschCircuit
public import Papers.arxiv_2101_02203.QTM
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Stage Circuit-to-QTM Translation and the Deutsch QTM

This module formalizes the circuit-to-QTM translation strategy and the Deutsch Quantum Turing
Machine from Section 6 of Giuseppe Corrente, *Translation of Quantum Circuits into Quantum Turing
Machines for Deutsch and Deutsch-Jozsa Problems* (`arXiv:2101.02203`):

- **Four-state control register (`QTMState`):** `Q = {Φ₀, Φ₁, Φ₂, Φ₃}` with `q₀ = Φ₀` and
  `F = {Φ₃}`.
- **General three-stage unitary translation (`threeStageQTM`):** Translates any three-stage
  quantum circuit `U₂ ∘ U₁ ∘ U₀` acting on initial state `|init⟩` into a stationary-unitary QTM
  that writes `init` from the blank tape at step 1 and applies `U₀`, `U₁`, `U₂` at steps 2, 3, 4,
  halting in `Φ₃` with exact step-by-step state correspondence (`threeStageQTM_run1` through
  `threeStageQTM_run4`).
- **Deutsch QTM (`deutschQTM`):** Instantiates the translation on 2-bit symbols
  `{00, 01, 10, 11} ∪ {□}` with `H ⊗ H`, `U_f`, and `H ⊗ I`. Proves:
  - Explicit evaluation of every numbered rule (6)–(18) (using the intended output `1 f(1)` in
    Rule 13, see `README.md` Formalization Notes).
  - Unitarity (`IsStationaryUnitary`) and Equation (5) normalization on every configuration.
  - All tape-superposition vs. rule-superposition algebraic equivalences:
    Eqs. (7)–(10) = (7a, 9a)–(8a, 10a) = (7b, 8b)–(9b, 10b) = (7c, 8c, 9c, 10c), and
    Eqs. (15)–(18) = (15d, 16d)–(17d, 18d).
  - Exact 4-step simulation of `deutschCircuit f` and final measurement correctness on the first
    tape bit.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2101_02203

open Finset Matrix Cslib.Quantum Cslib.BitString

/-- The four internal QTM control states `Q = {Φ₀, Φ₁, Φ₂, Φ₃}` used in Sections 6 and 7. -/
inductive QTMState : Type
  /-- Initial state `Φ₀`. -/
  | phi0
  /-- Post-initial-Hadamard state `Φ₁`. -/
  | phi1
  /-- Post-oracle state `Φ₂`. -/
  | phi2
  /-- Final (halting) state `Φ₃`. -/
  | phi3
  deriving DecidableEq

instance : Fintype QTMState where
  elems := {.phi0, .phi1, .phi2, .phi3}
  complete q := by cases q <;> simp

/-! ### Embedding register states at a fixed QTM control state -/

section EmbedAtState

variable {α : Type*}

/-- Embed a register state `ψ : EuclideanSpace ℂ α` into the single-cell QTM Hilbert space
`EuclideanSpace ℂ (QTMState × Option α)` at control state `q` (with `0` amplitude on blank tape
and all other control states). -/
noncomputable def embedAtState (q : QTMState) (ψ : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (QTMState × Option α) :=
  WithLp.toLp 2 fun p ↦
    if p.1 = q then
      match p.2 with
      | some w => ψ.ofLp w
      | none => 0
    else 0

/-- Evaluating `embedAtState q ψ` at `(q, some w)` returns `ψ.ofLp w`. -/
theorem embedAtState_apply_some (q : QTMState) (ψ : EuclideanSpace ℂ α) (w : α) :
    (embedAtState q ψ).ofLp (q, some w) = ψ.ofLp w := by
  simp [embedAtState]

/-- `embedAtState q ψ` vanishes at every control state `q' ≠ q`. -/
theorem embedAtState_apply_of_ne (q q' : QTMState) (hq : q' ≠ q) (ψ : EuclideanSpace ℂ α)
    (a : Option α) :
    (embedAtState q ψ).ofLp (q', a) = 0 := by
  simp [embedAtState, hq]

/-- `embedAtState q ψ` vanishes on the blank tape symbol `none`. -/
theorem embedAtState_apply_none (q q' : QTMState) (ψ : EuclideanSpace ℂ α) :
    (embedAtState q ψ).ofLp (q', none) = 0 := by
  by_cases h : q' = q <;> simp [embedAtState, h]

/-- `embedAtState q` sends basis vector `ket w` to `ket (q, some w)`. -/
theorem embedAtState_ket [DecidableEq α] (q : QTMState) (w : α) :
    embedAtState q (ket w) = ket (q, some w) := by
  ext ⟨q', a'⟩
  cases a' with
  | none => simp [embedAtState, ket_apply]
  | some w' =>
    by_cases hq : q' = q
    · subst hq; simp [embedAtState, ket_apply]
    · simp [embedAtState, ket_apply, hq]

/-- Measurement probability of observing a tape symbol `w ∈ S` in the final state `Φ₃` of a
QTM superposition `ψ` on single-cell configurations. -/
noncomputable def finalTapeProb (ψ : Cfg QTMState α →₀ ℂ) (S : Finset α) : ℝ :=
  ∑ w ∈ S, ‖ψ (singleCellCfg .phi3 (some w))‖ ^ 2

/-- For an embedded final state `Φ₃`, `finalTapeProb` equals `Cslib.Quantum.measureProb`. -/
theorem finalTapeProb_singleCellEmb_embedAtState [Fintype α] (ψ : EuclideanSpace ℂ α)
    (S : Finset α) :
    finalTapeProb (QTM.singleCellEmb (embedAtState .phi3 ψ)) S = measureProb ψ S := by
  simp only [finalTapeProb, measureProb]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [QTM.singleCellEmb_apply_singleCellCfg, embedAtState_apply_some]

end EmbedAtState

/-! ### General three-stage unitary circuit-to-QTM translation -/

section ThreeStage

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- State-advancing permutation `π` on `QTMState × Option α`:
- `(Φ₀, □) ↦ (Φ₀, init)`
- `(Φ₀, w) ↦ (Φ₁, w)`, `(Φ₁, w) ↦ (Φ₂, w)`, `(Φ₂, w) ↦ (Φ₃, w)`
- `(Φ₃, init) ↦ (Φ₀, □)`, `(Φ₃, w) ↦ (Φ₀, w)` for `w ≠ init`
- `(Φ₁, □), (Φ₂, □), (Φ₃, □)` fixed. -/
def stageShiftPerm (init : α) : Equiv.Perm (QTMState × Option α) where
  toFun
    | (.phi0, none) => (.phi0, some init)
    | (.phi0, some w) => (.phi1, some w)
    | (.phi1, some w) => (.phi2, some w)
    | (.phi2, some w) => (.phi3, some w)
    | (.phi3, some w) => if w = init then (.phi0, none) else (.phi0, some w)
    | (.phi1, none) => (.phi1, none)
    | (.phi2, none) => (.phi2, none)
    | (.phi3, none) => (.phi3, none)
  invFun
    | (.phi0, none) => (.phi3, some init)
    | (.phi0, some w) => if w = init then (.phi0, none) else (.phi3, some w)
    | (.phi1, some w) => (.phi0, some w)
    | (.phi2, some w) => (.phi1, some w)
    | (.phi3, some w) => (.phi2, some w)
    | (.phi1, none) => (.phi1, none)
    | (.phi2, none) => (.phi2, none)
    | (.phi3, none) => (.phi3, none)
  left_inv := by
    rintro ⟨q, a⟩
    cases q <;> cases a with
    | none => simp
    | some w =>
      by_cases hw : w = init <;> simp [hw]
  right_inv := by
    rintro ⟨q, a⟩
    cases q <;> cases a with
    | none => simp
    | some w =>
      by_cases hw : w = init <;> simp [hw]

/-- Permutation unitary matrix `P_π` sending `|p⟩ ↦ |π p⟩`. -/
noncomputable def permUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) : Matrix.unitaryGroup ι ℂ :=
  ⟨π⁻¹.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix,
      ← permMatrix_mul, inv_mul_cancel, permMatrix_one]⟩

/-- Entries of `permUnitary π`: `1` when `i = π j` and `0` otherwise. -/
theorem permUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) (i j : ι) :
    (permUnitary π : Matrix ι ι ℂ) i j = if i = π j then 1 else 0 := by
  by_cases h : i = π j
  · simp [permUnitary, h]
  · simp [permUnitary, h, Equiv.symm_apply_eq]

/-- Lift a unitary matrix on `α` to `Option α`, fixing the blank symbol `none`. -/
private def optionLiftMatrix (U : Matrix.unitaryGroup α ℂ) : Matrix (Option α) (Option α) ℂ
  | some w₂, some w₁ => (U : Matrix α α ℂ) w₂ w₁
  | none, none => 1
  | _, _ => 0

private noncomputable def optionLiftUnitary (U : Matrix.unitaryGroup α ℂ) :
    Matrix.unitaryGroup (Option α) ℂ :=
  ⟨optionLiftMatrix U, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a₂ a₁
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_option]
    have hU (x y : α) :
        ∑ k : α, (U : Matrix α α ℂ) x k * (starRingEnd ℂ) ((U : Matrix α α ℂ) y k) =
          if x = y then 1 else 0 := by
      have hmul : ((U : Matrix α α ℂ) * star (U : Matrix α α ℂ)) x y =
          (1 : Matrix α α ℂ) x y := congrFun (congrFun U.2.2 x) y
      simpa [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply]
        using hmul
    cases a₂ <;> cases a₁
    · simp [optionLiftMatrix]
    · simp [optionLiftMatrix]
    · simp [optionLiftMatrix]
    · simp [optionLiftMatrix, hU]⟩

private noncomputable def stageBlock (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    QTMState → Matrix.unitaryGroup (Option α) ℂ
  | .phi0 => optionLiftUnitary U₀
  | .phi1 => optionLiftUnitary U₁
  | .phi2 => optionLiftUnitary U₂
  | .phi3 => 1

/-- Underlying block-diagonal matrix for `stageBlockDiag`. -/
private noncomputable def stageBlockDiagMatrix (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    Matrix (QTMState × Option α) (QTMState × Option α) ℂ :=
  fun p₂ p₁ ↦ if p₂.1 = p₁.1 then (stageBlock U₀ U₁ U₂ p₂.1 : Matrix _ _ ℂ) p₂.2 p₁.2 else 0

/-- Block-diagonal unitary matrix applying `U₀` on `{Φ₀} × some`, `U₁` on `{Φ₁} × some`,
`U₂` on `{Φ₂} × some`, and the identity on `{Φ₃} × some` and all blank-symbol blocks. -/
noncomputable def stageBlockDiag (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    Matrix.unitaryGroup (QTMState × Option α) ℂ :=
  ⟨stageBlockDiagMatrix U₀ U₁ U₂, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨q₂, a₂⟩ ⟨q₁, a₁⟩
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, stageBlockDiagMatrix]
    have hq : ∑ q : QTMState, ∑ a : Option α,
        (if q₂ = q then (stageBlock U₀ U₁ U₂ q₂ : Matrix _ _ ℂ) a₂ a else 0) *
          star (if q₁ = q then (stageBlock U₀ U₁ U₂ q₁ : Matrix _ _ ℂ) a₁ a else 0) =
        if q₂ = q₁ then
          ∑ a : Option α, (stageBlock U₀ U₁ U₂ q₂ : Matrix _ _ ℂ) a₂ a *
            star ((stageBlock U₀ U₁ U₂ q₂ : Matrix _ _ ℂ) a₁ a)
        else 0 := by
      rw [Finset.sum_eq_single q₂]
      · by_cases h : q₂ = q₁
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro q _ hne
        simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ q₂) h
    rw [hq]
    by_cases h : q₂ = q₁
    · subst h
      let B : Matrix (Option α) (Option α) ℂ := (stageBlock U₀ U₁ U₂ q₂ : Matrix _ _ ℂ)
      have hmul : (B * star B) a₂ a₁ = (1 : Matrix (Option α) (Option α) ℂ) a₂ a₁ :=
        congrFun (congrFun (stageBlock U₀ U₁ U₂ q₂).2.2 a₂) a₁
      simpa [B, Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply,
        Prod.ext_iff] using hmul
    · simp [h, Prod.ext_iff]⟩

/-- The full unitary single-cell transition matrix `P_π * D` for a three-stage circuit
`U₂ ∘ U₁ ∘ U₀` starting from `|init⟩`. -/
noncomputable def threeStageUnitary (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    Matrix.unitaryGroup (QTMState × Option α) ℂ :=
  permUnitary (stageShiftPerm init) * stageBlockDiag U₀ U₁ U₂

/-- Explicit formula for every entry of `threeStageUnitary init U₀ U₁ U₂`. -/
theorem threeStageUnitary_apply (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ)
    (q₂ : QTMState) (a₂ : Option α) (q₁ : QTMState) (a₁ : Option α) :
    (threeStageUnitary init U₀ U₁ U₂ : Matrix _ _ ℂ) (q₂, a₂) (q₁, a₁) =
      match q₁, a₁ with
      | .phi0, none => if q₂ = .phi0 ∧ a₂ = some init then 1 else 0
      | .phi0, some w₁ =>
        match q₂, a₂ with
        | .phi1, some w₂ => (U₀ : Matrix α α ℂ) w₂ w₁
        | _, _ => 0
      | .phi1, some w₁ =>
        match q₂, a₂ with
        | .phi2, some w₂ => (U₁ : Matrix α α ℂ) w₂ w₁
        | _, _ => 0
      | .phi2, some w₁ =>
        match q₂, a₂ with
        | .phi3, some w₂ => (U₂ : Matrix α α ℂ) w₂ w₁
        | _, _ => 0
      | .phi3, some w₁ =>
        if w₁ = init then (if q₂ = .phi0 ∧ a₂ = none then 1 else 0)
        else (if q₂ = .phi0 ∧ a₂ = some w₁ then 1 else 0)
      | .phi1, none => if q₂ = .phi1 ∧ a₂ = none then 1 else 0
      | .phi2, none => if q₂ = .phi2 ∧ a₂ = none then 1 else 0
      | .phi3, none => if q₂ = .phi3 ∧ a₂ = none then 1 else 0 := by
  have hmul : (threeStageUnitary init U₀ U₁ U₂ :
        Matrix (QTMState × Option α) (QTMState × Option α) ℂ) =
      (permUnitary (stageShiftPerm init) : Matrix (QTMState × Option α) (QTMState × Option α) ℂ) *
        (stageBlockDiag U₀ U₁ U₂ : Matrix (QTMState × Option α) (QTMState × Option α) ℂ) := rfl
  rw [hmul, Matrix.mul_apply]
  simp_rw [permUnitary_apply]
  have hsingle : ∑ k : QTMState × Option α,
      (if (q₂, a₂) = stageShiftPerm init k then (1 : ℂ) else 0) *
        (stageBlockDiag U₀ U₁ U₂ : Matrix _ _ ℂ) k (q₁, a₁) =
      (stageBlockDiag U₀ U₁ U₂ : Matrix _ _ ℂ) ((stageShiftPerm init).symm (q₂, a₂)) (q₁, a₁) := by
    rw [Finset.sum_eq_single ((stageShiftPerm init).symm (q₂, a₂))]
    · simp
    · intro k _ hk
      have hne : (q₂, a₂) ≠ stageShiftPerm init k := by
        intro h
        exact hk ((Equiv.symm_apply_eq _).mpr h).symm
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  rw [hsingle]
  have hdiag (p₂ p₁ : QTMState × Option α) :
      (stageBlockDiag U₀ U₁ U₂ : Matrix _ _ ℂ) p₂ p₁ =
        if p₂.1 = p₁.1 then (stageBlock U₀ U₁ U₂ p₂.1 : Matrix _ _ ℂ) p₂.2 p₁.2 else 0 := rfl
  rw [hdiag]
  cases q₂ <;> cases a₂ with
  | none =>
    cases q₁ <;> cases a₁ <;>
      simp [stageShiftPerm, stageBlock, optionLiftUnitary, optionLiftMatrix, Matrix.one_apply,
        eq_comm]
  | some w₂ =>
    cases q₁ <;> cases a₁ with
    | none =>
      by_cases hw : w₂ = init <;>
        simp [stageShiftPerm, hw, stageBlock, optionLiftUnitary, optionLiftMatrix]
    | some w₁ =>
      by_cases h12 : w₂ = w₁
      · subst h12
        by_cases hw : w₂ = init <;>
          simp [stageShiftPerm, hw, stageBlock, optionLiftUnitary, optionLiftMatrix]
      · by_cases hw : w₂ = init
        · subst hw
          have hw1 : w₁ ≠ w₂ := Ne.symm h12
          simp [stageShiftPerm, h12, hw1, stageBlock, optionLiftUnitary, optionLiftMatrix]
        · by_cases hw1 : w₁ = init <;>
            simp [stageShiftPerm, hw, hw1, h12, stageBlock, optionLiftUnitary, optionLiftMatrix]

/-- The stationary-unitary Quantum Turing Machine translating a three-stage quantum circuit
`U₂ ∘ U₁ ∘ U₀` on initial basis state `|init⟩`. -/
noncomputable def threeStageQTM (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    QTM QTMState α :=
  QTM.ofStationaryUnitary .phi0 {.phi3} (threeStageUnitary init U₀ U₁ U₂)

/-- Initial state of `threeStageQTM` is `Φ₀`. -/
theorem threeStageQTM_q₀ (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    (threeStageQTM init U₀ U₁ U₂).q₀ = .phi0 := by
  rw [threeStageQTM]
  exact QTM.ofStationaryUnitary_q₀ .phi0 {.phi3} (threeStageUnitary init U₀ U₁ U₂)

/-- Single-cell transition matrix of `threeStageQTM` is `threeStageUnitary`. -/
theorem threeStageQTM_localMatrix (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    (threeStageQTM init U₀ U₁ U₂).localMatrix =
      (threeStageUnitary init U₀ U₁ U₂ : Matrix _ _ ℂ) := by
  rw [threeStageQTM]
  exact QTM.ofStationaryUnitary_localMatrix .phi0 {.phi3} (threeStageUnitary init U₀ U₁ U₂)

/-- Stationary transition amplitude of `threeStageQTM` equals the corresponding entry of
`threeStageUnitary`. -/
theorem threeStageQTM_δ_stay (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ)
    (a : Option α) (q : QTMState) (a' : Option α) (q' : QTMState) :
    (threeStageQTM init U₀ U₁ U₂).δ a q a' q' .stay =
      (threeStageUnitary init U₀ U₁ U₂ : Matrix _ _ ℂ) (q', a') (q, a) := by
  rw [threeStageQTM]
  exact QTM.ofStationaryUnitary_δ_stay .phi0 {.phi3} (threeStageUnitary init U₀ U₁ U₂) a q a' q'

/-- A configuration is final for `threeStageQTM` iff its control state is `Φ₃`. -/
theorem threeStageQTM_isFinalCfg_iff (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ)
    (c : Cfg QTMState α) :
    (threeStageQTM init U₀ U₁ U₂).IsFinalCfg c ↔ c.state = .phi3 := by
  rw [threeStageQTM, QTM.ofStationaryUnitary_isFinalCfg_iff, mem_singleton]

/-- Every `threeStageQTM` is stationary-unitary. -/
theorem threeStageQTM_isStationaryUnitary (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    (threeStageQTM init U₀ U₁ U₂).IsStationaryUnitary := by
  rw [threeStageQTM]
  exact QTM.ofStationaryUnitary_isStationaryUnitary .phi0 {.phi3} (threeStageUnitary init U₀ U₁ U₂)

/-- Every `threeStageQTM` satisfies Equation (5) normalization on every configuration. -/
theorem threeStageQTM_satisfiesNormalization (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    (threeStageQTM init U₀ U₁ U₂).SatisfiesNormalization :=
  QTM.isStationaryUnitary_satisfiesNormalization (threeStageQTM_isStationaryUnitary init U₀ U₁ U₂)

/-- Unitary action of `threeStageUnitary` on the blank initial state `(Φ₀, □)`. -/
theorem threeStageUnitary_step_blank (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    unitaryEquiv (threeStageUnitary init U₀ U₁ U₂) (ket (.phi0, none)) =
      embedAtState .phi0 (ket init) := by
  rw [embedAtState_ket]
  ext ⟨q₂, a₂⟩
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [threeStageUnitary_apply]
  simp [Prod.ext_iff]

/-- Unitary action of `threeStageUnitary` on an embedded `Φ₀` state applies `U₀` and moves to
`Φ₁`. -/
theorem threeStageUnitary_step_phi0 (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ)
    (ψ : EuclideanSpace ℂ α) :
    unitaryEquiv (threeStageUnitary init U₀ U₁ U₂) (embedAtState .phi0 ψ) =
      embedAtState .phi1 (unitaryEquiv U₀ ψ) := by
  ext ⟨q₂, a₂⟩
  rw [unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  have hq : ∀ q₁ : QTMState, q₁ ≠ .phi0 →
      ∑ a₁ : Option α,
        (threeStageUnitary init U₀ U₁ U₂ : Matrix _ _ ℂ) (q₂, a₂) (q₁, a₁) *
          (embedAtState .phi0 ψ).ofLp (q₁, a₁) = 0 := by
    intro q₁ hq₁
    refine sum_eq_zero fun a₁ _ ↦ ?_
    rw [embedAtState_apply_of_ne .phi0 q₁ hq₁, mul_zero]
  rw [Finset.sum_eq_single QTMState.phi0 (fun q₁ _ h ↦ hq q₁ h) (fun h ↦ absurd (mem_univ _) h)]
  rw [Fintype.sum_option, embedAtState_apply_none, mul_zero, zero_add]
  simp_rw [embedAtState_apply_some, threeStageUnitary_apply]
  cases q₂ <;> cases a₂ with
  | none => simp [embedAtState]
  | some w₂ => simp [embedAtState, unitaryEquiv_apply, mulVec, dotProduct]

/-- Unitary action of `threeStageUnitary` on an embedded `Φ₁` state applies `U₁` and moves to
`Φ₂`. -/
theorem threeStageUnitary_step_phi1 (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ)
    (ψ : EuclideanSpace ℂ α) :
    unitaryEquiv (threeStageUnitary init U₀ U₁ U₂) (embedAtState .phi1 ψ) =
      embedAtState .phi2 (unitaryEquiv U₁ ψ) := by
  ext ⟨q₂, a₂⟩
  rw [unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  have hq : ∀ q₁ : QTMState, q₁ ≠ .phi1 →
      ∑ a₁ : Option α,
        (threeStageUnitary init U₀ U₁ U₂ : Matrix _ _ ℂ) (q₂, a₂) (q₁, a₁) *
          (embedAtState .phi1 ψ).ofLp (q₁, a₁) = 0 := by
    intro q₁ hq₁
    refine sum_eq_zero fun a₁ _ ↦ ?_
    rw [embedAtState_apply_of_ne .phi1 q₁ hq₁, mul_zero]
  rw [Finset.sum_eq_single QTMState.phi1 (fun q₁ _ h ↦ hq q₁ h) (fun h ↦ absurd (mem_univ _) h)]
  rw [Fintype.sum_option, embedAtState_apply_none, mul_zero, zero_add]
  simp_rw [embedAtState_apply_some, threeStageUnitary_apply]
  cases q₂ <;> cases a₂ with
  | none => simp [embedAtState]
  | some w₂ => simp [embedAtState, unitaryEquiv_apply, mulVec, dotProduct]

/-- Unitary action of `threeStageUnitary` on an embedded `Φ₂` state applies `U₂` and moves to
`Φ₃`. -/
theorem threeStageUnitary_step_phi2 (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ)
    (ψ : EuclideanSpace ℂ α) :
    unitaryEquiv (threeStageUnitary init U₀ U₁ U₂) (embedAtState .phi2 ψ) =
      embedAtState .phi3 (unitaryEquiv U₂ ψ) := by
  ext ⟨q₂, a₂⟩
  rw [unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  have hq : ∀ q₁ : QTMState, q₁ ≠ .phi2 →
      ∑ a₁ : Option α,
        (threeStageUnitary init U₀ U₁ U₂ : Matrix _ _ ℂ) (q₂, a₂) (q₁, a₁) *
          (embedAtState .phi2 ψ).ofLp (q₁, a₁) = 0 := by
    intro q₁ hq₁
    refine sum_eq_zero fun a₁ _ ↦ ?_
    rw [embedAtState_apply_of_ne .phi2 q₁ hq₁, mul_zero]
  rw [Finset.sum_eq_single QTMState.phi2 (fun q₁ _ h ↦ hq q₁ h) (fun h ↦ absurd (mem_univ _) h)]
  rw [Fintype.sum_option, embedAtState_apply_none, mul_zero, zero_add]
  simp_rw [embedAtState_apply_some, threeStageUnitary_apply]
  cases q₂ <;> cases a₂ with
  | none => simp [embedAtState]
  | some w₂ => simp [embedAtState, unitaryEquiv_apply, mulVec, dotProduct]

/-- Step 1 of `threeStageQTM`: starting from blank tape `(Φ₀, □)`, writes `init` in state `Φ₀`. -/
theorem threeStageQTM_run1 (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    (threeStageQTM init U₀ U₁ U₂).runFromBlank 1 =
      QTM.singleCellEmb (embedAtState .phi0 (ket init)) := by
  have hU := threeStageQTM_isStationaryUnitary init U₀ U₁ U₂
  rw [QTM.runFromBlank_eq_singleCellEmb hU 1]
  have hmat : (⟨(threeStageQTM init U₀ U₁ U₂).localMatrix, hU.unitary⟩ :
      Matrix.unitaryGroup (QTMState × Option α) ℂ) = threeStageUnitary init U₀ U₁ U₂ :=
    Subtype.ext (threeStageQTM_localMatrix init U₀ U₁ U₂)
  rw [Function.iterate_one, hmat, threeStageQTM_q₀]
  exact congrArg QTM.singleCellEmb (threeStageUnitary_step_blank init U₀ U₁ U₂)

/-- Step 2 of `threeStageQTM`: applies `U₀` to `|init⟩` and enters state `Φ₁`. -/
theorem threeStageQTM_run2 (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    (threeStageQTM init U₀ U₁ U₂).runFromBlank 2 =
      QTM.singleCellEmb (embedAtState .phi1 (unitaryEquiv U₀ (ket init))) := by
  have hU := threeStageQTM_isStationaryUnitary init U₀ U₁ U₂
  rw [QTM.runFromBlank_succ _ 1, threeStageQTM_run1, QTM.step_singleCellEmb hU]
  have hmat : (⟨(threeStageQTM init U₀ U₁ U₂).localMatrix, hU.unitary⟩ :
      Matrix.unitaryGroup (QTMState × Option α) ℂ) = threeStageUnitary init U₀ U₁ U₂ :=
    Subtype.ext (threeStageQTM_localMatrix init U₀ U₁ U₂)
  rw [hmat, threeStageUnitary_step_phi0]

/-- Step 3 of `threeStageQTM`: applies `U₁` to `U₀ |init⟩` and enters state `Φ₂`. -/
theorem threeStageQTM_run3 (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    (threeStageQTM init U₀ U₁ U₂).runFromBlank 3 =
      QTM.singleCellEmb (embedAtState .phi2 (unitaryEquiv U₁ (unitaryEquiv U₀ (ket init)))) := by
  have hU := threeStageQTM_isStationaryUnitary init U₀ U₁ U₂
  rw [QTM.runFromBlank_succ _ 2, threeStageQTM_run2, QTM.step_singleCellEmb hU]
  have hmat : (⟨(threeStageQTM init U₀ U₁ U₂).localMatrix, hU.unitary⟩ :
      Matrix.unitaryGroup (QTMState × Option α) ℂ) = threeStageUnitary init U₀ U₁ U₂ :=
    Subtype.ext (threeStageQTM_localMatrix init U₀ U₁ U₂)
  rw [hmat, threeStageUnitary_step_phi1]

/-- Step 4 of `threeStageQTM`: applies `U₂` to `U₁ U₀ |init⟩` and halts in state `Φ₃`. -/
theorem threeStageQTM_run4 (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    (threeStageQTM init U₀ U₁ U₂).runFromBlank 4 =
      QTM.singleCellEmb
        (embedAtState .phi3 (unitaryEquiv U₂ (unitaryEquiv U₁ (unitaryEquiv U₀ (ket init))))) := by
  have hU := threeStageQTM_isStationaryUnitary init U₀ U₁ U₂
  rw [QTM.runFromBlank_succ _ 3, threeStageQTM_run3, QTM.step_singleCellEmb hU]
  have hmat : (⟨(threeStageQTM init U₀ U₁ U₂).localMatrix, hU.unitary⟩ :
      Matrix.unitaryGroup (QTMState × Option α) ℂ) = threeStageUnitary init U₀ U₁ U₂ :=
    Subtype.ext (threeStageQTM_localMatrix init U₀ U₁ U₂)
  rw [hmat, threeStageUnitary_step_phi2]

/-- At step 4, every configuration in the support of `threeStageQTM` is in the final state `Φ₃`
(Section 6 final-superposition condition). -/
theorem threeStageQTM_run4_isFinal (init : α) (U₀ U₁ U₂ : Matrix.unitaryGroup α ℂ) :
    (threeStageQTM init U₀ U₁ U₂).IsFinalSuperposition
      ((threeStageQTM init U₀ U₁ U₂).runFromBlank 4) := by
  rw [QTM.isFinalSuperposition_iff, threeStageQTM_run4]
  intro c hc
  rw [Finsupp.mem_support_iff] at hc
  by_cases hlr : c.tape.left = ∅ ∧ c.tape.right = ∅
  · rw [cfg_eq_singleCellCfg hlr.1 hlr.2, QTM.singleCellEmb_apply_singleCellCfg] at hc
    by_cases hq : c.state = .phi3
    · exact (threeStageQTM_isFinalCfg_iff init U₀ U₁ U₂ c).mpr hq
    · exfalso
      exact hc (embedAtState_apply_of_ne .phi3 c.state hq _ _)
  · exact absurd (QTM.singleCellEmb_apply_of_ne_blank _ c hlr) hc

end ThreeStage

/-! ### Section 6: The Deutsch Quantum Turing Machine (Rules 6–18) -/

/-- The Section 6 Quantum Turing Machine for the Deutsch problem (`Q = {Φ₀, Φ₁, Φ₂, Φ₃}`,
tape alphabet `{00, 01, 10, 11} ∪ {□}`, `q₀ = Φ₀`, `F = {Φ₃}`). -/
noncomputable def deutschQTM (f : Bool → Bool) : QTM QTMState (Fin 2 → Bool) :=
  threeStageQTM (pairBits false true)
    (hadamardLayer 2 2 le_rfl).matrix
    (oracleGate (fun x : Fin 1 → Bool ↦ f (x 0))).matrix
    (hadamardLayer 2 1 (by omega)).matrix

/-- Characterization of `deutschQTM` as a `threeStageQTM`. -/
theorem deutschQTM_eq_threeStageQTM (f : Bool → Bool) :
    deutschQTM f =
      threeStageQTM (pairBits false true)
        (hadamardLayer 2 2 le_rfl).matrix
        (oracleGate (fun x : Fin 1 → Bool ↦ f (x 0))).matrix
        (hadamardLayer 2 1 (by omega)).matrix := by
  simp [deutschQTM]

/-- Unitarity of `deutschQTM f` on all configurations (Section 6). -/
theorem deutschQTM_isStationaryUnitary (f : Bool → Bool) :
    (deutschQTM f).IsStationaryUnitary :=
  threeStageQTM_isStationaryUnitary _ _ _ _

/-- Equation (5) holds on every configuration of `deutschQTM f`. -/
theorem deutschQTM_satisfiesNormalization (f : Bool → Bool) :
    (deutschQTM f).SatisfiesNormalization :=
  threeStageQTM_satisfiesNormalization _ _ _ _

/-- Section 6, Rule (6): `δ(□, Φ₀, 01, Φ₀, N) = 1`. -/
theorem deutschQTM_rule6 (f : Bool → Bool) :
    (deutschQTM f).δ none .phi0 (some (pairBits false true)) .phi0 .stay = 1 := by
  rw [deutschQTM_eq_threeStageQTM, threeStageQTM_δ_stay, threeStageUnitary_apply]
  simp

/-- Section 6, Rules (7)–(10):
- Rule (7): `δ(01, Φ₀, 00, Φ₁, N) = 1/2`
- Rule (8): `δ(01, Φ₀, 01, Φ₁, N) = -1/2`
- Rule (9): `δ(01, Φ₀, 10, Φ₁, N) = 1/2`
- Rule (10): `δ(01, Φ₀, 11, Φ₁, N) = -1/2`. -/
theorem deutschQTM_rules7_to_10 (f : Bool → Bool) (a b : Bool) :
    (deutschQTM f).δ (some (pairBits false true)) .phi0 (some (pairBits a b)) .phi1 .stay =
      ((signVal b : ℝ) : ℂ) * (1 / 2 : ℂ) := by
  rw [deutschQTM_eq_threeStageQTM, threeStageQTM_δ_stay, threeStageUnitary_apply]
  dsimp only
  have hcol : ((hadamardLayer 2 2 le_rfl).matrix : Matrix _ _ ℂ)
      (pairBits a b) (pairBits false true) =
      ((hadamardLayer 2 2 le_rfl).eval (ket (pairBits false true))).ofLp (pairBits a b) := by
    simp [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
  rw [hcol, deutschCircuit_stage1]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, smul_eq_mul, ket_apply, pairBits_eq_iff]
  cases a <;> cases b <;> simp [signVal]

/-- Section 6, Rules (11)–(14): `δ(x y, Φ₁, x (y ⊕ f x), Φ₂, N) = 1` (with `1 f(1)` in Rule 13;
see `README.md` Formalization Notes). -/
theorem deutschQTM_rules11_to_14 (f : Bool → Bool) (x y : Bool) :
    (deutschQTM f).δ (some (pairBits x y)) .phi1
      (some (pairBits x (y ^^ f x))) .phi2 .stay = 1 := by
  rw [deutschQTM_eq_threeStageQTM, threeStageQTM_δ_stay, threeStageUnitary_apply]
  dsimp only
  rw [← PlacedGate.eval_ket_apply]
  have hket := oracleGate_eval_ket (fun z : Fin 1 → Bool ↦ f (z 0)) (fun _ ↦ x) y
  have hsnoc (a b : Bool) : Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ a) b = pairBits a b := by
    funext i
    fin_cases i
    · simp
    · change Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin 1 ↦ a) b 1 = pairBits a b 1
      rw [pairBits_one]
      exact Fin.snoc_last (α := fun _ ↦ Bool) b (fun _ : Fin 1 ↦ a)
  rw [hsnoc x y, hsnoc x (y ^^ f x)] at hket
  rw [hket, ket_apply]
  simp

/-- Section 6, Rules (15)–(18):
- Rule (15): `δ(0 x, Φ₂, 0 x, Φ₃, N) = 1/√2`
- Rule (16): `δ(0 x, Φ₂, 1 x, Φ₃, N) = 1/√2`
- Rule (17): `δ(1 x, Φ₂, 0 x, Φ₃, N) = 1/√2`
- Rule (18): `δ(1 x, Φ₂, 1 x, Φ₃, N) = -1/√2`. -/
theorem deutschQTM_rules15_to_18 (f : Bool → Bool) (a b x : Bool) :
    (deutschQTM f).δ (some (pairBits a x)) .phi2 (some (pairBits b x)) .phi3 .stay =
      ((signVal (a && b) : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [deutschQTM_eq_threeStageQTM, threeStageQTM_δ_stay, threeStageUnitary_apply]
  dsimp only
  have hcol : ((hadamardLayer 2 1 (by omega)).matrix : Matrix _ _ ℂ)
      (pairBits b x) (pairBits a x) =
      ((hadamardLayer 2 1 (by omega)).eval (ket (pairBits a x))).ofLp (pairBits b x) := by
    simp [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
  rw [hcol, hadamardLayer_one_eval, hadamardOn_eval_ket]
  have hz : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h0 : Function.update (pairBits a x) 0 false = pairBits false x := by
    funext i; fin_cases i <;> simp
  have h1 : Function.update (pairBits a x) 0 true = pairBits true x := by
    funext i; fin_cases i <;> simp
  rw [hz, h0, h1]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply,
    pairBits_eq_iff, pairBits_zero, and_true]
  cases a <;> cases b <;> simp [signVal]

/-! ### Section 6: Tape-superposition vs. rule-superposition equivalences (7a–10c, 15d–18d) -/

/-- Section 6, Equations (7a, 9a)–(8a, 10a), (7b, 8b)–(9b, 10b), and (7c, 8c, 9c, 10c):
replacing rule multiplicity (7)–(10) by partial or full tape superposition yields the exact same
`Φ₁` quantum state in `Qubits 2`. -/
theorem deutschQTM_superposition_equivalences_7_to_10 :
    let invSqrt2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    let state7_10 : Qubits 2 :=
      (1 / 2 : ℂ) • ket (pairBits false false) - (1 / 2 : ℂ) • ket (pairBits false true) +
        (1 / 2 : ℂ) • ket (pairBits true false) - (1 / 2 : ℂ) • ket (pairBits true true)
    let state7a_10a : Qubits 2 :=
      invSqrt2 • (invSqrt2 • (ket (pairBits false false) + ket (pairBits true false))) -
        invSqrt2 • (invSqrt2 • (ket (pairBits false true) + ket (pairBits true true)))
    let state7b_10b : Qubits 2 :=
      invSqrt2 • (invSqrt2 • (ket (pairBits false false) - ket (pairBits false true))) +
        invSqrt2 • (invSqrt2 • (ket (pairBits true false) - ket (pairBits true true)))
    let state7c_10c : Qubits 2 :=
      (1 / 2 : ℂ) •
        ((ket (pairBits false false) - ket (pairBits false true)) +
          (ket (pairBits true false) - ket (pairBits true true)))
    state7_10 = state7a_10a ∧ state7_10 = state7b_10b ∧ state7_10 = state7c_10c ∧
      state7_10 = (hadamardLayer 2 2 le_rfl).eval (ket (pairBits false true)) := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext w
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, hsq]
    ring
  · ext w
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, hsq]
    ring
  · ext w
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul]
    ring
  · rw [deutschCircuit_stage1]
    ext w
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul]
    ring

/-- Section 6, Equations (15d, 16d) and (17d, 18d): rewriting Rules (15)–(18) with tape
superposition gives the exact `H ⊗ I` image of `|0, x⟩` and `|1, x⟩`. -/
theorem deutschQTM_superposition_equivalences_15_to_18 (x : Bool) :
    let invSqrt2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    (hadamardLayer 2 1 (by omega)).eval (ket (pairBits false x)) =
      invSqrt2 • (ket (pairBits false x) + ket (pairBits true x)) ∧
    (hadamardLayer 2 1 (by omega)).eval (ket (pairBits true x)) =
      invSqrt2 • (ket (pairBits false x) - ket (pairBits true x)) := by
  have hstep (a : Bool) :
      (hadamardLayer 2 1 (by omega)).eval (ket (pairBits a x)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (ket (pairBits false x) + ((signVal a : ℝ) : ℂ) • ket (pairBits true x)) := by
    rw [hadamardLayer_one_eval, hadamardOn_eval_ket]
    have hz : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    have h0 : Function.update (pairBits a x) 0 false = pairBits false x := by
      funext i; fin_cases i <;> simp
    have h1 : Function.update (pairBits a x) 0 true = pairBits true x := by
      funext i; fin_cases i <;> simp
    rw [hz, h0, h1, pairBits_zero]
  constructor
  · simpa [signVal_false] using hstep false
  · simpa [signVal_true, sub_eq_add_neg] using hstep true

/-! ### Section 6: Exact 4-step simulation of the Deutsch circuit -/

/-- Section 6 main theorem: after 4 steps from the blank tape, `deutschQTM f` halts in a
superposition of final configurations (`Φ₃`) whose tape register equals the exact final state of
`deutschCircuit f`. -/
theorem deutschQTM_simulates_deutschCircuit (f : Bool → Bool) :
    (deutschQTM f).IsFinalSuperposition ((deutschQTM f).runFromBlank 4) ∧
    (deutschQTM f).runFromBlank 4 =
      QTM.singleCellEmb (embedAtState .phi3 ((deutschCircuit f).run (pairBits false true))) := by
  refine ⟨threeStageQTM_run4_isFinal _ _ _ _, ?_⟩
  rw [deutschQTM, threeStageQTM_run4, deutschCircuit_run_eq_stages]
  rfl

/-- Section 6 correctness: reading the first tape bit of `deutschQTM f` at step 4 (in final state
`Φ₃`) yields `0` with probability `1` if `f` is constant, and `1` with probability `1` if `f` is
balanced. -/
theorem deutschQTM_solves_deutsch (f : Bool → Bool) :
    (IsConstant f →
      finalTapeProb ((deutschQTM f).runFromBlank 4) (topRegisterEvent (fun _ : Fin 1 ↦ false)) =
        1) ∧
    (IsBalanced f →
      finalTapeProb ((deutschQTM f).runFromBlank 4) (topRegisterEvent (fun _ : Fin 1 ↦ true)) =
        1) := by
  rw [(deutschQTM_simulates_deutschCircuit f).2, finalTapeProb_singleCellEmb_embedAtState,
    finalTapeProb_singleCellEmb_embedAtState, ← topRegisterProb_eq_measureProb,
    ← topRegisterProb_eq_measureProb]
  exact deutschCircuit_measure_top f

end Papers.arxiv_2101_02203
