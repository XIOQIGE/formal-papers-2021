module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01828.PauliTransfer

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Qubit Rotation Pauli-Transfer Peeling and Appendix A Worked Example

Proves exact single-qubit rotation (`R_X, R_Y, R_Z`) 2-copy Pauli-transfer pullbacks,
off-diagonal annihilation after two distinct rotation axes, parameter peeling theorems for
`circuit2CopyExpect` and `circuit2CopyDerivSq`, and the Appendix A 2-qubit worked example
(`main.tex:754-790`).

## Main definitions

* `RotAxis`, `RotAxis.gadget`: rotation axes `{X, Y, Z}` and their PQC realizations.
* `avgRotPullback`, `derivRotPullback`, `diagAvgRot`, `diagDerivRot`: exact 2-copy transfer
  operators for averaged and differentiated single-qubit rotations.
* `appendixA_pqc`: the 2-qubit, 6-parameter circuit of Appendix A (`main.tex:761`).

## Main results

* `conj_pauliString_rotAxis`: exact `n`-qubit Pauli conjugation by `R_X`, `R_Y`, or `R_Z`.
* `avgRotPullback_pauliDiag`, `derivRotPullback_pauliDiag`,
  `avgRotPullback_two_axes_eq_zero_of_ne`: diagonality preservation and off-diagonal annihilation.
* `uniformExpect_circuit2CopyExpect_append_rot`,
  `uniformExpect_circuit2CopyDerivSq_append_rot_ne`,
  `uniformExpect_circuit2CopyDerivSq_append_rot_eq`: parameter-peeling theorems.
* `appendixA_variance_eq`: exact verification `Var(∂_{θ₀} ⟨X ⊗ X⟩) = (1 / 16) * (3 / 4)`
  (`main.tex:789`).
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum

/-! ### Uniform single-qubit rotation conjugation (`R_X, R_Y, R_Z`) and parameter peeling -/

/-- Rotation axis `X`, `Y`, or `Z`. -/
inductive RotAxis : Type
  | X
  | Y
  | Z
  deriving DecidableEq

/-- Pauli index (`Fin 4`) of a rotation axis: `X ↦ 1`, `Y ↦ 2`, `Z ↦ 3`. -/
@[expose] def RotAxis.idx : RotAxis → Fin 4
  | .X => 1
  | .Y => 2
  | .Z => 3

/-- Pauli index of `RotAxis.X`. -/
@[simp] theorem RotAxis.idx_X : RotAxis.X.idx = 1 := rfl
/-- Pauli index of `RotAxis.Y`. -/
@[simp] theorem RotAxis.idx_Y : RotAxis.Y.idx = 2 := rfl
/-- Pauli index of `RotAxis.Z`. -/
@[simp] theorem RotAxis.idx_Z : RotAxis.Z.idx = 3 := rfl

/-- Orthogonal Pauli partner swapped with `a` under rotation about `ax`. -/
@[expose] def RotAxis.partner : RotAxis → Fin 4 → Fin 4
  | .X, 2 => 3
  | .X, 3 => 2
  | .Y, 3 => 1
  | .Y, 1 => 3
  | .Z, 1 => 2
  | .Z, 2 => 1
  | _, a => a

/-- Partner of identity `0` under any rotation axis. -/
@[simp] theorem RotAxis.partner_zero (ax : RotAxis) : ax.partner 0 = 0 := by cases ax <;> rfl
/-- Partner of `X` under `R_X`. -/
@[simp] theorem RotAxis.partner_X_one : RotAxis.X.partner 1 = 1 := rfl
/-- Partner of `Y` under `R_X`. -/
@[simp] theorem RotAxis.partner_X_two : RotAxis.X.partner 2 = 3 := rfl
/-- Partner of `Z` under `R_X`. -/
@[simp] theorem RotAxis.partner_X_three : RotAxis.X.partner 3 = 2 := rfl
/-- Partner of `X` under `R_Y`. -/
@[simp] theorem RotAxis.partner_Y_one : RotAxis.Y.partner 1 = 3 := rfl
/-- Partner of `Y` under `R_Y`. -/
@[simp] theorem RotAxis.partner_Y_two : RotAxis.Y.partner 2 = 2 := rfl
/-- Partner of `Z` under `R_Y`. -/
@[simp] theorem RotAxis.partner_Y_three : RotAxis.Y.partner 3 = 1 := rfl
/-- Partner of `X` under `R_Z`. -/
@[simp] theorem RotAxis.partner_Z_one : RotAxis.Z.partner 1 = 2 := rfl
/-- Partner of `Y` under `R_Z`. -/
@[simp] theorem RotAxis.partner_Z_two : RotAxis.Z.partner 2 = 1 := rfl
/-- Partner of `Z` under `R_Z`. -/
@[simp] theorem RotAxis.partner_Z_three : RotAxis.Z.partner 3 = 3 := rfl

/-- Sine-term sign in `R_ax(t)† σ_a R_ax(t) = cos t σ_a + sgn sin t σ_{partner a}`. -/
@[expose] def RotAxis.sinSign : RotAxis → Fin 4 → ℝ
  | .X, 2 => -1
  | .X, 3 => 1
  | .Y, 3 => -1
  | .Y, 1 => 1
  | .Z, 1 => -1
  | .Z, 2 => 1
  | _, _ => 0

/-- Sine sign of identity `0` under any rotation axis. -/
@[simp] theorem RotAxis.sinSign_zero (ax : RotAxis) : ax.sinSign 0 = 0 := by cases ax <;> rfl
/-- Sine sign of `X` under `R_X`. -/
@[simp] theorem RotAxis.sinSign_X_one : RotAxis.X.sinSign 1 = 0 := rfl
/-- Sine sign of `Y` under `R_X`. -/
@[simp] theorem RotAxis.sinSign_X_two : RotAxis.X.sinSign 2 = -1 := rfl
/-- Sine sign of `Z` under `R_X`. -/
@[simp] theorem RotAxis.sinSign_X_three : RotAxis.X.sinSign 3 = 1 := rfl
/-- Sine sign of `X` under `R_Y`. -/
@[simp] theorem RotAxis.sinSign_Y_one : RotAxis.Y.sinSign 1 = 1 := rfl
/-- Sine sign of `Y` under `R_Y`. -/
@[simp] theorem RotAxis.sinSign_Y_two : RotAxis.Y.sinSign 2 = 0 := rfl
/-- Sine sign of `Z` under `R_Y`. -/
@[simp] theorem RotAxis.sinSign_Y_three : RotAxis.Y.sinSign 3 = -1 := rfl
/-- Sine sign of `X` under `R_Z`. -/
@[simp] theorem RotAxis.sinSign_Z_one : RotAxis.Z.sinSign 1 = -1 := rfl
/-- Sine sign of `Y` under `R_Z`. -/
@[simp] theorem RotAxis.sinSign_Z_two : RotAxis.Z.sinSign 2 = 1 := rfl
/-- Sine sign of `Z` under `R_Z`. -/
@[simp] theorem RotAxis.sinSign_Z_three : RotAxis.Z.sinSign 3 = 0 := rfl

/-- Single-qubit rotation matrix `R_ax(t)`. -/
noncomputable def RotAxis.mat : RotAxis → ℝ → Matrix Bool Bool ℂ
  | .X, t => rotX t
  | .Y, t => rotY t
  | .Z, t => rotZ t

/-- Single-qubit `Gate 1` lift of `R_ax(t)`. -/
noncomputable def RotAxis.gate : RotAxis → ℝ → Gate 1
  | .X, t => gateRotX t
  | .Y, t => gateRotY t
  | .Z, t => gateRotZ t

/-- PQC gadget implementing `R_ax(θ_k)` on qubit `q`. -/
noncomputable def RotAxis.gadget {n m : ℕ} : RotAxis → Fin n → Fin m → PQC n m
  | .X, q, k => [.rotX q k]
  | .Y, q, k => rotYGadget q k
  | .Z, q, k => [.rotZ q k]

/-- `RotAxis.gadget` realizes `place (singleWire q) (ax.gate (θ k))`. -/
theorem RotAxis.gadget_unitary {n m : ℕ} (ax : RotAxis) (q : Fin n) (k : Fin m)
    (θ : Fin m → ℝ) :
    (ax.gadget q k).unitary θ = place (singleWire q) (ax.gate (θ k)) := by
  cases ax
  · rw [RotAxis.gadget, RotAxis.gate, PQC.unitary_cons, PQC.unitary_nil, one_mul,
      ParameterizedGate.toPlacedGate_rotX]; rfl
  · exact rotYGadget_unitary q k θ
  · rw [RotAxis.gadget, RotAxis.gate, PQC.unitary_cons, PQC.unitary_nil, one_mul,
      ParameterizedGate.toPlacedGate_rotZ]; rfl

/-- Exact `paramCount` of `RotAxis.gadget ax q k`. -/
theorem RotAxis.gadget_paramCount {n m : ℕ} (ax : RotAxis) (q : Fin n) (k j : Fin m) :
    (ax.gadget q k).paramCount j = if j = k then 1 else 0 := by
  cases ax
  · simp [RotAxis.gadget, PQC.paramCount_cons, eq_comm]
  · simp [RotAxis.gadget, rotYGadget_paramCount, eq_comm]
  · simp [RotAxis.gadget, PQC.paramCount_cons, eq_comm]

/-- `RotAxis.X.gadget q k` is `[.rotX q k]`. -/
theorem RotAxis.gadget_X {n m : ℕ} (q : Fin n) (k : Fin m) :
    RotAxis.X.gadget q k = [.rotX q k] := by unfold gadget; rfl

/-- `RotAxis.Y.gadget q k` is `rotYGadget q k`. -/
theorem RotAxis.gadget_Y {n m : ℕ} (q : Fin n) (k : Fin m) :
    RotAxis.Y.gadget q k = rotYGadget q k := by unfold gadget; rfl

/-- `RotAxis.Z.gadget q k` is `[.rotZ q k]`. -/
theorem RotAxis.gadget_Z {n m : ℕ} (q : Fin n) (k : Fin m) :
    RotAxis.Z.gadget q k = [.rotZ q k] := by unfold gadget; rfl

/-- `RotAxis.gadget ax q k` has `paramCount j = 0` whenever `j ≠ k`. -/
theorem RotAxis.gadget_paramCount_ne {n m : ℕ} (ax : RotAxis) (q : Fin n) {k j : Fin m}
    (hjk : j ≠ k) :
    (ax.gadget q k).paramCount j = 0 := by
  simp only [RotAxis.gadget_paramCount, iff_false_intro hjk, ↓reduceIte]

/-- Exact 1-qubit Pauli conjugation for `R_ax(t)` (`ax ∈ {X, Y, Z}`). -/
private theorem conj_pauliOp_rotAxis (ax : RotAxis) (a : Fin 4) (t : ℝ) :
    (ax.mat t)ᴴ * pauliOp a * ax.mat t =
      if a = 0 ∨ a = ax.idx then pauliOp a
      else ((Real.cos t : ℝ) : ℂ) • pauliOp a +
        (((ax.sinSign a * Real.sin t : ℝ) : ℂ)) • pauliOp (ax.partner a) := by
  have hcos2 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at h
  have hsin2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have h := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at h
  have hpyth : Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (t / 2)
  have hexp_pos : Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) =
      ((Real.cos (t / 2) : ℝ) : ℂ) + ((Real.sin (t / 2) : ℝ) : ℂ) * Complex.I := by
    have h : Complex.I * ((t / 2 : ℝ) : ℂ) = ((t / 2 : ℝ) : ℂ) * Complex.I := by ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) =
      ((Real.cos (t / 2) : ℝ) : ℂ) - ((Real.sin (t / 2) : ℝ) : ℂ) * Complex.I := by
    have h : -Complex.I * ((t / 2 : ℝ) : ℂ) = ((-(t / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  ext y x
  cases ax <;> fin_cases a <;> cases y <;> cases x <;>
    apply Complex.ext <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, RotAxis.mat, RotAxis.idx,
      RotAxis.partner, RotAxis.sinSign, Fin.reduceEq, or_self, or_true, or_false,
      ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Fintype.sum_bool,
      rotX_apply, rotY_apply, rotZ_apply, pauliOp_zero, pauliOp_one, pauliOp_two, pauliOp_three,
      Matrix.one_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      hexp_pos, hexp_neg,
      Complex.star_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
      hcos2, hsin2]
  all_goals first | linear_combination hpyth | linear_combination -hpyth | ring

/-- Exact `n`-qubit Pauli conjugation for `place (singleWire q) (ax.gate t)`. -/
theorem conj_pauliString_rotAxis {n : ℕ} (ax : RotAxis) (q : Fin n) (p : Fin n → Fin 4)
    (t : ℝ) :
    (place (singleWire q) (ax.gate t) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
        pauliString p *
        (place (singleWire q) (ax.gate t) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      if p q = 0 ∨ p q = ax.idx then pauliString p
      else ((Real.cos t : ℝ) : ℂ) • pauliString p +
        (((ax.sinSign (p q) * Real.sin t : ℝ) : ℂ)) •
          pauliString (Function.update p q (ax.partner (p q))) := by
  have hUM : ∀ a b : Bool,
      (ax.gate t : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b) =
        ax.mat t a b := by
    intro a b
    cases ax
    · exact gateRotX_apply t _ _
    · exact gateRotY_apply t _ _
    · exact gateRotZ_apply t _ _
  rw [place_single_conj_pauliString q (ax.gate t) (ax.mat t) hUM p, conj_pauliOp_rotAxis]
  ext y x
  split_ifs with hfix
  · simp only [pauliString_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliString_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),
      ← Finset.mul_prod_erase Finset.univ
        (fun i => pauliOp (Function.update p q (ax.partner (p q)) i) (y i) (x i))
        (Finset.mem_univ q),
      Function.update_self]
    have herase :
        (∏ i ∈ Finset.univ.erase q,
          pauliOp (Function.update p q (ax.partner (p q)) i) (y i) (x i)) =
        ∏ i ∈ Finset.univ.erase q, pauliOp (p i) (y i) (x i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [herase]
    ring

/-- Backward 2-copy transfer operator for an averaged (undifferentiated) rotation `R_ax` on
qubit `q`:
* fixes `(p₁ q, p₂ q) ∈ {0, ax} × {0, ax}`,
* averages orthogonal pairs `(u, v) ↦ (1/2) (T(u, v) + sgn(u) sgn(v) T(partner u, partner v))`,
* annihilates mixed fixed/orthogonal pairs! -/
noncomputable def avgRotPullback {n : ℕ} (ax : RotAxis) (q : Fin n) (T : PauliPairTensor n) :
    PauliPairTensor n :=
  fun p₁ p₂ =>
    if (p₁ q = 0 ∨ p₁ q = ax.idx) ∧ (p₂ q = 0 ∨ p₂ q = ax.idx) then T p₁ p₂
    else if ¬(p₁ q = 0 ∨ p₁ q = ax.idx) ∧ ¬(p₂ q = 0 ∨ p₂ q = ax.idx) then
      (1 / 2) * (T p₁ p₂ +
        ax.sinSign (p₁ q) * ax.sinSign (p₂ q) *
          T (Function.update p₁ q (ax.partner (p₁ q)))
            (Function.update p₂ q (ax.partner (p₂ q))))
    else 0

/-- Application formula for `avgRotPullback`. -/
theorem avgRotPullback_apply {n : ℕ} (ax : RotAxis) (q : Fin n) (T : PauliPairTensor n)
    (p₁ p₂ : Fin n → Fin 4) :
    avgRotPullback ax q T p₁ p₂ =
      if (p₁ q = 0 ∨ p₁ q = ax.idx) ∧ (p₂ q = 0 ∨ p₂ q = ax.idx) then T p₁ p₂
      else if ¬(p₁ q = 0 ∨ p₁ q = ax.idx) ∧ ¬(p₂ q = 0 ∨ p₂ q = ax.idx) then
        (1 / 2) * (T p₁ p₂ +
          ax.sinSign (p₁ q) * ax.sinSign (p₂ q) *
            T (Function.update p₁ q (ax.partner (p₁ q)))
              (Function.update p₂ q (ax.partner (p₂ q))))
      else 0 := by
  unfold avgRotPullback; rfl

/-- Backward 2-copy transfer operator for a differentiated squared rotation `R_ax` on qubit `q`:
annihilates all fixed coordinates `{0, ax}` and agrees with `avgRotPullback` on orthogonal pairs! -/
noncomputable def derivRotPullback {n : ℕ} (ax : RotAxis) (q : Fin n) (T : PauliPairTensor n) :
    PauliPairTensor n :=
  fun p₁ p₂ =>
    if ¬(p₁ q = 0 ∨ p₁ q = ax.idx) ∧ ¬(p₂ q = 0 ∨ p₂ q = ax.idx) then
      (1 / 2) * (T p₁ p₂ +
        ax.sinSign (p₁ q) * ax.sinSign (p₂ q) *
          T (Function.update p₁ q (ax.partner (p₁ q)))
            (Function.update p₂ q (ax.partner (p₂ q))))
    else 0

/-- Application formula for `derivRotPullback`. -/
theorem derivRotPullback_apply {n : ℕ} (ax : RotAxis) (q : Fin n) (T : PauliPairTensor n)
    (p₁ p₂ : Fin n → Fin 4) :
    derivRotPullback ax q T p₁ p₂ =
      if ¬(p₁ q = 0 ∨ p₁ q = ax.idx) ∧ ¬(p₂ q = 0 ∨ p₂ q = ax.idx) then
        (1 / 2) * (T p₁ p₂ +
          ax.sinSign (p₁ q) * ax.sinSign (p₂ q) *
            T (Function.update p₁ q (ax.partner (p₁ q)))
              (Function.update p₂ q (ax.partner (p₂ q))))
      else 0 := by
  unfold derivRotPullback; rfl

/-- Diagonal averaged rotation pullback on qubit `q`. -/
noncomputable def diagAvgRot {n : ℕ} (ax : RotAxis) (q : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  fun p =>
    if p q = 0 ∨ p q = ax.idx then w p
    else (1 / 2) * (w p + w (Function.update p q (ax.partner (p q))))

/-- Application formula for `diagAvgRot`. -/
theorem diagAvgRot_apply {n : ℕ} (ax : RotAxis) (q : Fin n) (w : (Fin n → Fin 4) → ℝ)
    (p : Fin n → Fin 4) :
    diagAvgRot ax q w p =
      if p q = 0 ∨ p q = ax.idx then w p
      else (1 / 2) * (w p + w (Function.update p q (ax.partner (p q)))) := by
  unfold diagAvgRot; rfl

/-- Diagonal differentiated rotation pullback on qubit `q`. -/
noncomputable def diagDerivRot {n : ℕ} (ax : RotAxis) (q : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  fun p =>
    if p q = 0 ∨ p q = ax.idx then 0
    else (1 / 2) * (w p + w (Function.update p q (ax.partner (p q))))

/-- Application formula for `diagDerivRot`. -/
theorem diagDerivRot_apply {n : ℕ} (ax : RotAxis) (q : Fin n) (w : (Fin n → Fin 4) → ℝ)
    (p : Fin n → Fin 4) :
    diagDerivRot ax q w p =
      if p q = 0 ∨ p q = ax.idx then 0
      else (1 / 2) * (w p + w (Function.update p q (ax.partner (p q)))) := by
  unfold diagDerivRot; rfl

private theorem rotAxis_partner_invol (ax : RotAxis) (a : Fin 4) :
    ax.partner (ax.partner a) = a := by
  cases ax <;> fin_cases a <;> rfl

private theorem rotAxis_sinSign_sq (ax : RotAxis) {a : Fin 4} (ha : ¬(a = 0 ∨ a = ax.idx)) :
    (ax.sinSign a) ^ 2 = 1 := by
  cases ax <;> fin_cases a <;> simp [RotAxis.idx, RotAxis.sinSign] at ha ⊢

private theorem rotAxis_sinSign_partner (ax : RotAxis) (a : Fin 4) :
    ax.sinSign (ax.partner a) = -ax.sinSign a := by
  cases ax <;> fin_cases a <;> norm_num [RotAxis.sinSign, RotAxis.partner]

/-- `avgRotPullback` preserves diagonality! -/
theorem avgRotPullback_pauliDiag {n : ℕ} (ax : RotAxis) (q : Fin n)
    (w : (Fin n → Fin 4) → ℝ) :
    avgRotPullback ax q (pauliDiag w) = pauliDiag (diagAvgRot ax q w) := by
  funext p₁ p₂
  simp only [avgRotPullback_apply, pauliDiag_apply, diagAvgRot_apply]
  have hpart_eq :
      Function.update p₁ q (ax.partner (p₁ q)) = Function.update p₂ q (ax.partner (p₂ q)) ↔
        p₁ = p₂ := by
    constructor
    · intro h
      funext i
      by_cases hi : i = q
      · subst hi
        have hq := congrFun h i
        simp only [Function.update_self] at hq
        rw [← rotAxis_partner_invol ax (p₁ i), hq, rotAxis_partner_invol]
      · have := congrFun h i; simpa [Function.update_of_ne hi] using this
    · rintro rfl; rfl
  by_cases hp : p₁ = p₂
  · subst hp
    by_cases hfix : p₁ q = 0 ∨ p₁ q = ax.idx
    · simp [hfix]
    · have hsq := rotAxis_sinSign_sq ax hfix
      simp only [hfix, not_false_eq_true, and_self, ↓reduceIte]
      rw [← sq, hsq, one_mul]
  · simp only [hp, ↓reduceIte, hpart_eq]
    split_ifs <;> ring

/-- `derivRotPullback` preserves diagonality! -/
theorem derivRotPullback_pauliDiag {n : ℕ} (ax : RotAxis) (q : Fin n)
    (w : (Fin n → Fin 4) → ℝ) :
    derivRotPullback ax q (pauliDiag w) = pauliDiag (diagDerivRot ax q w) := by
  funext p₁ p₂
  simp only [derivRotPullback_apply, pauliDiag_apply, diagDerivRot_apply]
  have hpart_eq :
      Function.update p₁ q (ax.partner (p₁ q)) = Function.update p₂ q (ax.partner (p₂ q)) ↔
        p₁ = p₂ := by
    constructor
    · intro h
      funext i
      by_cases hi : i = q
      · subst hi
        have hq := congrFun h i
        simp only [Function.update_self] at hq
        rw [← rotAxis_partner_invol ax (p₁ i), hq, rotAxis_partner_invol]
      · have := congrFun h i; simpa [Function.update_of_ne hi] using this
    · rintro rfl; rfl
  by_cases hp : p₁ = p₂
  · subst hp
    by_cases hfix : p₁ q = 0 ∨ p₁ q = ax.idx
    · simp [hfix]
    · have hsq := rotAxis_sinSign_sq ax hfix
      simp only [hfix, not_false_eq_true, and_self, ↓reduceIte]
      rw [← sq, hsq, one_mul]
  · simp only [hp, ↓reduceIte, hpart_eq]
    split_ifs <;> ring

/-- **Off-diagonal annihilation**: composing `avgRotPullback` along two distinct axes on qubit `q`
eliminates every pair `(p₁, p₂)` with `p₁ q ≠ p₂ q`. -/
theorem avgRotPullback_two_axes_eq_zero_of_ne {n : ℕ} {ax₁ ax₂ : RotAxis} (hne : ax₁ ≠ ax₂)
    (q : Fin n) (T : PauliPairTensor n) {p₁ p₂ : Fin n → Fin 4} (h : p₁ q ≠ p₂ q) :
    avgRotPullback ax₁ q (avgRotPullback ax₂ q T) p₁ p₂ = 0 := by
  unfold avgRotPullback
  simp only [Function.update_self]
  cases ax₁ <;> cases ax₂
  all_goals try exact absurd rfl hne
  all_goals
    generalize h1q : p₁ q = a at h ⊢
    generalize h2q : p₂ q = b at h ⊢
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h |
      simp [RotAxis.idx, RotAxis.partner]

/-! ### Exact 1D-integral peeling theorems for `R_X, R_Y, R_Z` -/

private theorem integral_rot_pair_avg {n : ℕ} (ax : RotAxis) (q : Fin n)
    (T : PauliPairTensor n) (F : (Fin n → Fin 4) → ℝ) :
    (2 * Real.pi)⁻¹ *
      ∫ t in (-Real.pi)..Real.pi,
        (∑ p₁ : Fin n → Fin 4, ∑ p₂ : Fin n → Fin 4,
          T p₁ p₂ *
            (if p₁ q = 0 ∨ p₁ q = ax.idx then F p₁
              else Real.cos t * F p₁ +
                ax.sinSign (p₁ q) * Real.sin t *
                  F (Function.update p₁ q (ax.partner (p₁ q)))) *
            (if p₂ q = 0 ∨ p₂ q = ax.idx then F p₂
              else Real.cos t * F p₂ +
                ax.sinSign (p₂ q) * Real.sin t *
                  F (Function.update p₂ q (ax.partner (p₂ q))))) =
      ∑ p₁ : Fin n → Fin 4, ∑ p₂ : Fin n → Fin 4,
        avgRotPullback ax q T p₁ p₂ * F p₁ * F p₂ := by
  have hterm_int : ∀ p₁ p₂ : Fin n → Fin 4,
      (2 * Real.pi)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi,
          T p₁ p₂ *
            (if p₁ q = 0 ∨ p₁ q = ax.idx then F p₁
              else Real.cos t * F p₁ +
                ax.sinSign (p₁ q) * Real.sin t *
                  F (Function.update p₁ q (ax.partner (p₁ q)))) *
            (if p₂ q = 0 ∨ p₂ q = ax.idx then F p₂
              else Real.cos t * F p₂ +
                ax.sinSign (p₂ q) * Real.sin t *
                  F (Function.update p₂ q (ax.partner (p₂ q)))) =
        if (p₁ q = 0 ∨ p₁ q = ax.idx) ∧ (p₂ q = 0 ∨ p₂ q = ax.idx) then
          T p₁ p₂ * F p₁ * F p₂
        else if ¬(p₁ q = 0 ∨ p₁ q = ax.idx) ∧ ¬(p₂ q = 0 ∨ p₂ q = ax.idx) then
          (1 / 2) * T p₁ p₂ * F p₁ * F p₂ +
            (1 / 2) * (ax.sinSign (p₁ q) * ax.sinSign (p₂ q) * T p₁ p₂) *
              F (Function.update p₁ q (ax.partner (p₁ q))) *
              F (Function.update p₂ q (ax.partner (p₂ q)))
        else 0 := by
    intro p₁ p₂
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
    by_cases h1 : p₁ q = 0 ∨ p₁ q = ax.idx <;> by_cases h2 : p₂ q = 0 ∨ p₂ q = ax.idx
    · simp only [h1, h2, and_self, ↓reduceIte, intervalIntegral.integral_const, smul_eq_mul, hsub]
      field_simp [hpi]
    · simp only [h1, h2, and_false, not_true_eq_false, false_and, ↓reduceIte]
      have hexp : (fun t : ℝ => T p₁ p₂ * F p₁ *
          (Real.cos t * F p₂ + ax.sinSign (p₂ q) * Real.sin t *
            F (Function.update p₂ q (ax.partner (p₂ q))))) =
          fun t => (T p₁ p₂ * F p₁ * F p₂) * Real.cos t +
            (T p₁ p₂ * F p₁ * ax.sinSign (p₂ q) *
              F (Function.update p₂ q (ax.partner (p₂ q)))) * Real.sin t := by
        funext t; ring
      rw [hexp, intervalIntegral.integral_add
        ((Real.continuous_cos.const_mul _).intervalIntegrable _ _)
        ((Real.continuous_sin.const_mul _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_neg_pi_pi, integral_sin_neg_pi_pi]
      ring
    · simp only [h1, h2, false_and, not_true_eq_false, and_false, ↓reduceIte]
      have hexp : (fun t : ℝ => T p₁ p₂ *
          (Real.cos t * F p₁ + ax.sinSign (p₁ q) * Real.sin t *
            F (Function.update p₁ q (ax.partner (p₁ q)))) * F p₂) =
          fun t => (T p₁ p₂ * F p₁ * F p₂) * Real.cos t +
            (T p₁ p₂ * ax.sinSign (p₁ q) *
              F (Function.update p₁ q (ax.partner (p₁ q))) * F p₂) * Real.sin t := by
        funext t; ring
      rw [hexp, intervalIntegral.integral_add
        ((Real.continuous_cos.const_mul _).intervalIntegrable _ _)
        ((Real.continuous_sin.const_mul _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_neg_pi_pi, integral_sin_neg_pi_pi]
      ring
    · simp only [h1, h2, and_self, not_false_eq_true, ↓reduceIte]
      set A := T p₁ p₂ * F p₁ * F p₂
      set B := T p₁ p₂ * ax.sinSign (p₁ q) * ax.sinSign (p₂ q) *
        F (Function.update p₁ q (ax.partner (p₁ q))) *
        F (Function.update p₂ q (ax.partner (p₂ q)))
      set C := T p₁ p₂ * (F p₁ * ax.sinSign (p₂ q) *
          F (Function.update p₂ q (ax.partner (p₂ q))) +
        ax.sinSign (p₁ q) * F (Function.update p₁ q (ax.partner (p₁ q))) * F p₂)
      have hexp : (fun t : ℝ => T p₁ p₂ *
          (Real.cos t * F p₁ + ax.sinSign (p₁ q) * Real.sin t *
            F (Function.update p₁ q (ax.partner (p₁ q)))) *
          (Real.cos t * F p₂ + ax.sinSign (p₂ q) * Real.sin t *
            F (Function.update p₂ q (ax.partner (p₂ q))))) =
          fun t => A * (Real.cos t) ^ 2 + B * (Real.sin t) ^ 2 +
            C * (Real.cos t * Real.sin t) := by
        funext t; simp only [A, B, C]; ring
      have hc1 : IntervalIntegrable (fun t => A * (Real.cos t) ^ 2) MeasureTheory.volume
          (-Real.pi) Real.pi :=
        (continuous_const.mul ((continuous_pow 2).comp Real.continuous_cos)).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun t => B * (Real.sin t) ^ 2) MeasureTheory.volume
          (-Real.pi) Real.pi :=
        (continuous_const.mul ((continuous_pow 2).comp Real.continuous_sin)).intervalIntegrable _ _
      have hc3 : IntervalIntegrable (fun t => C * (Real.cos t * Real.sin t)) MeasureTheory.volume
          (-Real.pi) Real.pi :=
        (continuous_const.mul (Real.continuous_cos.mul Real.continuous_sin)).intervalIntegrable _ _
      rw [hexp, intervalIntegral.integral_add (hc1.add hc2) hc3,
        intervalIntegral.integral_add hc1 hc2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_cos_mul_sin_neg_pi_pi, mul_zero, add_zero,
        mul_add, mul_left_comm _ A, mul_left_comm _ B,
        integral_cos_sq_neg_pi_pi, integral_sin_sq_neg_pi_pi]
      simp only [A, B]; ring
  -- Swap real interval integral past finite sum
  have hreal_sum : ∀ (s : Finset (Fin n → Fin 4)) (g : (Fin n → Fin 4) → ℝ → ℝ),
      (∀ i ∈ s, Continuous (g i)) →
      (∫ t in (-Real.pi)..Real.pi, ∑ i ∈ s, g i t) =
        ∑ i ∈ s, ∫ t in (-Real.pi)..Real.pi, g i t := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [intervalIntegral.integral_add
        ((hg i (Finset.mem_insert_self i s)).intervalIntegrable _ _)
        ((continuous_finsetSum s fun k hk =>
          hg k (Finset.mem_insert_of_mem hk)).intervalIntegrable _ _),
        ih fun k hk => hg k (Finset.mem_insert_of_mem hk)]
  have hcont_t : ∀ p₁ p₂ : Fin n → Fin 4,
      Continuous fun t : ℝ =>
        T p₁ p₂ *
          (if p₁ q = 0 ∨ p₁ q = ax.idx then F p₁
            else Real.cos t * F p₁ +
              ax.sinSign (p₁ q) * Real.sin t *
                F (Function.update p₁ q (ax.partner (p₁ q)))) *
          (if p₂ q = 0 ∨ p₂ q = ax.idx then F p₂
            else Real.cos t * F p₂ +
              ax.sinSign (p₂ q) * Real.sin t *
                F (Function.update p₂ q (ax.partner (p₂ q)))) := by
    intro p₁ p₂
    refine (continuous_const.mul ?_).mul ?_
    · split_ifs
      · exact continuous_const
      · exact (Real.continuous_cos.mul continuous_const).add
          ((continuous_const.mul Real.continuous_sin).mul continuous_const)
    · split_ifs
      · exact continuous_const
      · exact (Real.continuous_cos.mul continuous_const).add
          ((continuous_const.mul Real.continuous_sin).mul continuous_const)
  rw [hreal_sum Finset.univ
      (fun p₁ t => ∑ p₂ : Fin n → Fin 4,
        T p₁ p₂ *
          (if p₁ q = 0 ∨ p₁ q = ax.idx then F p₁
            else Real.cos t * F p₁ +
              ax.sinSign (p₁ q) * Real.sin t *
                F (Function.update p₁ q (ax.partner (p₁ q)))) *
          (if p₂ q = 0 ∨ p₂ q = ax.idx then F p₂
            else Real.cos t * F p₂ +
              ax.sinSign (p₂ q) * Real.sin t *
                F (Function.update p₂ q (ax.partner (p₂ q)))))
      (fun p₁ _ => continuous_finsetSum _ fun p₂ _ => hcont_t p₁ p₂), Finset.mul_sum]
  have hstep1 :
      (∑ p₁ : Fin n → Fin 4, (2 * Real.pi)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi, ∑ p₂ : Fin n → Fin 4,
          T p₁ p₂ *
            (if p₁ q = 0 ∨ p₁ q = ax.idx then F p₁
              else Real.cos t * F p₁ +
                ax.sinSign (p₁ q) * Real.sin t *
                  F (Function.update p₁ q (ax.partner (p₁ q)))) *
            (if p₂ q = 0 ∨ p₂ q = ax.idx then F p₂
              else Real.cos t * F p₂ +
                ax.sinSign (p₂ q) * Real.sin t *
                  F (Function.update p₂ q (ax.partner (p₂ q))))) =
      (∑ p₁ : Fin n → Fin 4, ∑ p₂ : Fin n → Fin 4,
        if (p₁ q = 0 ∨ p₁ q = ax.idx) ∧ (p₂ q = 0 ∨ p₂ q = ax.idx) then
          T p₁ p₂ * F p₁ * F p₂
        else if ¬(p₁ q = 0 ∨ p₁ q = ax.idx) ∧ ¬(p₂ q = 0 ∨ p₂ q = ax.idx) then
          (1 / 2) * T p₁ p₂ * F p₁ * F p₂ else 0) +
      (∑ p₁ : Fin n → Fin 4, ∑ p₂ : Fin n → Fin 4,
        if ¬(p₁ q = 0 ∨ p₁ q = ax.idx) ∧ ¬(p₂ q = 0 ∨ p₂ q = ax.idx) then
          (1 / 2) * (ax.sinSign (p₁ q) * ax.sinSign (p₂ q) * T p₁ p₂) *
            F (Function.update p₁ q (ax.partner (p₁ q))) *
            F (Function.update p₂ q (ax.partner (p₂ q)))
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [hreal_sum Finset.univ
        (fun p₂ t =>
          T p₁ p₂ *
            (if p₁ q = 0 ∨ p₁ q = ax.idx then F p₁
              else Real.cos t * F p₁ +
                ax.sinSign (p₁ q) * Real.sin t *
                  F (Function.update p₁ q (ax.partner (p₁ q)))) *
            (if p₂ q = 0 ∨ p₂ q = ax.idx then F p₂
              else Real.cos t * F p₂ +
                ax.sinSign (p₂ q) * Real.sin t *
                  F (Function.update p₂ q (ax.partner (p₂ q)))))
        (fun p₂ _ => hcont_t p₁ p₂), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [hterm_int p₁ p₂]
    by_cases h1 : p₁ q = 0 ∨ p₁ q = ax.idx <;> by_cases h2 : p₂ q = 0 ∨ p₂ q = ax.idx <;>
      simp [h1, h2]
  rw [hstep1]
  -- Reindex the second sum via the partner involution on qubit `q`!
  let peq : (Fin n → Fin 4) ≃ (Fin n → Fin 4) :=
    { toFun := fun p => Function.update p q (ax.partner (p q))
      invFun := fun p => Function.update p q (ax.partner (p q))
      left_inv := fun p => by
        funext i; by_cases hi : i = q
        · subst hi; simp [rotAxis_partner_invol]
        · simp [Function.update_of_ne hi]
      right_inv := fun p => by
        funext i; by_cases hi : i = q
        · subst hi; simp [rotAxis_partner_invol]
        · simp [Function.update_of_ne hi] }
  have hpart_orth : ∀ a : Fin 4, ¬(ax.partner a = 0 ∨ ax.partner a = ax.idx) ↔
      ¬(a = 0 ∨ a = ax.idx) := by
    intro a; cases ax <;> fin_cases a <;> simp [RotAxis.idx, RotAxis.partner]
  have hsum2 :
      (∑ p₁ : Fin n → Fin 4, ∑ p₂ : Fin n → Fin 4,
        if ¬(p₁ q = 0 ∨ p₁ q = ax.idx) ∧ ¬(p₂ q = 0 ∨ p₂ q = ax.idx) then
          (1 / 2) * (ax.sinSign (p₁ q) * ax.sinSign (p₂ q) * T p₁ p₂) *
            F (Function.update p₁ q (ax.partner (p₁ q))) *
            F (Function.update p₂ q (ax.partner (p₂ q)))
        else 0) =
      ∑ p₁ : Fin n → Fin 4, ∑ p₂ : Fin n → Fin 4,
        if ¬(p₁ q = 0 ∨ p₁ q = ax.idx) ∧ ¬(p₂ q = 0 ∨ p₂ q = ax.idx) then
          (1 / 2) * (ax.sinSign (p₁ q) * ax.sinSign (p₂ q) *
            T (Function.update p₁ q (ax.partner (p₁ q)))
              (Function.update p₂ q (ax.partner (p₂ q)))) * F p₁ * F p₂
        else 0 := by
    refine Fintype.sum_equiv peq _ _ fun p₁ => ?_
    refine Fintype.sum_equiv peq _ _ fun p₂ => ?_
    have h1 : peq p₁ = Function.update p₁ q (ax.partner (p₁ q)) := rfl
    have h2 : peq p₂ = Function.update p₂ q (ax.partner (p₂ q)) := rfl
    have h1inv : Function.update (peq p₁) q (ax.partner (peq p₁ q)) = p₁ := peq.left_inv p₁
    have h2inv : Function.update (peq p₂) q (ax.partner (peq p₂ q)) = p₂ := peq.left_inv p₂
    have hq1 : peq p₁ q = ax.partner (p₁ q) := by simp [peq]
    have hq2 : peq p₂ q = ax.partner (p₂ q) := by simp [peq]
    rw [h1inv, h2inv]
    simp only [hq1, hq2, hpart_orth, rotAxis_sinSign_partner, h1, h2]
    split_ifs <;> ring
  rw [hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  unfold avgRotPullback
  by_cases h1 : p₁ q = 0 ∨ p₁ q = ax.idx <;> by_cases h2 : p₂ q = 0 ∨ p₂ q = ax.idx <;>
    simp [h1, h2]
  ring

private theorem integral_rot_pair_deriv {n : ℕ} (ax : RotAxis) (q : Fin n)
    (T : PauliPairTensor n) (F : (Fin n → Fin 4) → ℝ) :
    (2 * Real.pi)⁻¹ *
      ∫ t in (-Real.pi)..Real.pi,
        (∑ p₁ : Fin n → Fin 4, ∑ p₂ : Fin n → Fin 4,
          T p₁ p₂ *
            (if p₁ q = 0 ∨ p₁ q = ax.idx then 0
              else -Real.sin t * F p₁ +
                ax.sinSign (p₁ q) * Real.cos t *
                  F (Function.update p₁ q (ax.partner (p₁ q)))) *
            (if p₂ q = 0 ∨ p₂ q = ax.idx then 0
              else -Real.sin t * F p₂ +
                ax.sinSign (p₂ q) * Real.cos t *
                  F (Function.update p₂ q (ax.partner (p₂ q))))) =
      ∑ p₁ : Fin n → Fin 4, ∑ p₂ : Fin n → Fin 4,
        derivRotPullback ax q T p₁ p₂ * F p₁ * F p₂ := by
  have hreal_sum : ∀ (s : Finset (Fin n → Fin 4)) (g : (Fin n → Fin 4) → ℝ → ℝ),
      (∀ i ∈ s, Continuous (g i)) →
      (∫ t in (-Real.pi)..Real.pi, ∑ i ∈ s, g i t) =
        ∑ i ∈ s, ∫ t in (-Real.pi)..Real.pi, g i t := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [intervalIntegral.integral_add
        ((hg i (Finset.mem_insert_self i s)).intervalIntegrable _ _)
        ((continuous_finsetSum s fun k hk =>
          hg k (Finset.mem_insert_of_mem hk)).intervalIntegrable _ _),
        ih fun k hk => hg k (Finset.mem_insert_of_mem hk)]
  have hcont_t : ∀ p₁ p₂ : Fin n → Fin 4,
      Continuous fun t : ℝ =>
        T p₁ p₂ *
          (if p₁ q = 0 ∨ p₁ q = ax.idx then 0
            else -Real.sin t * F p₁ +
              ax.sinSign (p₁ q) * Real.cos t *
                F (Function.update p₁ q (ax.partner (p₁ q)))) *
          (if p₂ q = 0 ∨ p₂ q = ax.idx then 0
            else -Real.sin t * F p₂ +
              ax.sinSign (p₂ q) * Real.cos t *
                F (Function.update p₂ q (ax.partner (p₂ q)))) := by
    intro p₁ p₂
    refine (continuous_const.mul ?_).mul ?_
    · split_ifs
      · exact continuous_const
      · exact (Real.continuous_sin.neg.mul continuous_const).add
          ((continuous_const.mul Real.continuous_cos).mul continuous_const)
    · split_ifs
      · exact continuous_const
      · exact (Real.continuous_sin.neg.mul continuous_const).add
          ((continuous_const.mul Real.continuous_cos).mul continuous_const)
  rw [hreal_sum Finset.univ
      (fun p₁ t => ∑ p₂ : Fin n → Fin 4,
        T p₁ p₂ *
          (if p₁ q = 0 ∨ p₁ q = ax.idx then 0
            else -Real.sin t * F p₁ +
              ax.sinSign (p₁ q) * Real.cos t *
                F (Function.update p₁ q (ax.partner (p₁ q)))) *
          (if p₂ q = 0 ∨ p₂ q = ax.idx then 0
            else -Real.sin t * F p₂ +
              ax.sinSign (p₂ q) * Real.cos t *
                F (Function.update p₂ q (ax.partner (p₂ q)))))
      (fun p₁ _ => continuous_finsetSum _ fun p₂ _ => hcont_t p₁ p₂), Finset.mul_sum]
  have hterm_int : ∀ p₁ p₂ : Fin n → Fin 4,
      (2 * Real.pi)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi,
          T p₁ p₂ *
            (if p₁ q = 0 ∨ p₁ q = ax.idx then 0
              else -Real.sin t * F p₁ +
                ax.sinSign (p₁ q) * Real.cos t *
                  F (Function.update p₁ q (ax.partner (p₁ q)))) *
            (if p₂ q = 0 ∨ p₂ q = ax.idx then 0
              else -Real.sin t * F p₂ +
                ax.sinSign (p₂ q) * Real.cos t *
                  F (Function.update p₂ q (ax.partner (p₂ q)))) =
        if ¬(p₁ q = 0 ∨ p₁ q = ax.idx) ∧ ¬(p₂ q = 0 ∨ p₂ q = ax.idx) then
          (1 / 2) * T p₁ p₂ * F p₁ * F p₂ +
            (1 / 2) * (ax.sinSign (p₁ q) * ax.sinSign (p₂ q) * T p₁ p₂) *
              F (Function.update p₁ q (ax.partner (p₁ q))) *
              F (Function.update p₂ q (ax.partner (p₂ q)))
        else 0 := by
    intro p₁ p₂
    by_cases h1 : p₁ q = 0 ∨ p₁ q = ax.idx <;> by_cases h2 : p₂ q = 0 ∨ p₂ q = ax.idx
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte]
      set A := T p₁ p₂ * F p₁ * F p₂
      set B := T p₁ p₂ * ax.sinSign (p₁ q) * ax.sinSign (p₂ q) *
        F (Function.update p₁ q (ax.partner (p₁ q))) *
        F (Function.update p₂ q (ax.partner (p₂ q)))
      set C := -T p₁ p₂ * (F p₁ * ax.sinSign (p₂ q) *
          F (Function.update p₂ q (ax.partner (p₂ q))) +
        ax.sinSign (p₁ q) * F (Function.update p₁ q (ax.partner (p₁ q))) * F p₂)
      have hexp : (fun t : ℝ => T p₁ p₂ *
          (-Real.sin t * F p₁ + ax.sinSign (p₁ q) * Real.cos t *
            F (Function.update p₁ q (ax.partner (p₁ q)))) *
          (-Real.sin t * F p₂ + ax.sinSign (p₂ q) * Real.cos t *
            F (Function.update p₂ q (ax.partner (p₂ q))))) =
          fun t => A * (Real.sin t) ^ 2 + B * (Real.cos t) ^ 2 +
            C * (Real.cos t * Real.sin t) := by
        funext t; simp only [A, B, C]; ring
      have hc1 : IntervalIntegrable (fun t => A * (Real.sin t) ^ 2) MeasureTheory.volume
          (-Real.pi) Real.pi :=
        (continuous_const.mul ((continuous_pow 2).comp Real.continuous_sin)).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun t => B * (Real.cos t) ^ 2) MeasureTheory.volume
          (-Real.pi) Real.pi :=
        (continuous_const.mul ((continuous_pow 2).comp Real.continuous_cos)).intervalIntegrable _ _
      have hc3 : IntervalIntegrable (fun t => C * (Real.cos t * Real.sin t)) MeasureTheory.volume
          (-Real.pi) Real.pi :=
        (continuous_const.mul (Real.continuous_cos.mul Real.continuous_sin)).intervalIntegrable _ _
      rw [hexp, intervalIntegral.integral_add (hc1.add hc2) hc3,
        intervalIntegral.integral_add hc1 hc2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_cos_mul_sin_neg_pi_pi, mul_zero, add_zero,
        mul_add, mul_left_comm _ A, mul_left_comm _ B,
        integral_sin_sq_neg_pi_pi, integral_cos_sq_neg_pi_pi]
      simp only [A, B]; ring
  have hstep1 :
      (∑ p₁ : Fin n → Fin 4, (2 * Real.pi)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi, ∑ p₂ : Fin n → Fin 4,
          T p₁ p₂ *
            (if p₁ q = 0 ∨ p₁ q = ax.idx then 0
              else -Real.sin t * F p₁ +
                ax.sinSign (p₁ q) * Real.cos t *
                  F (Function.update p₁ q (ax.partner (p₁ q)))) *
            (if p₂ q = 0 ∨ p₂ q = ax.idx then 0
              else -Real.sin t * F p₂ +
                ax.sinSign (p₂ q) * Real.cos t *
                  F (Function.update p₂ q (ax.partner (p₂ q))))) =
      (∑ p₁ : Fin n → Fin 4, ∑ p₂ : Fin n → Fin 4,
        if ¬(p₁ q = 0 ∨ p₁ q = ax.idx) ∧ ¬(p₂ q = 0 ∨ p₂ q = ax.idx) then
          (1 / 2) * T p₁ p₂ * F p₁ * F p₂ else 0) +
      (∑ p₁ : Fin n → Fin 4, ∑ p₂ : Fin n → Fin 4,
        if ¬(p₁ q = 0 ∨ p₁ q = ax.idx) ∧ ¬(p₂ q = 0 ∨ p₂ q = ax.idx) then
          (1 / 2) * (ax.sinSign (p₁ q) * ax.sinSign (p₂ q) * T p₁ p₂) *
            F (Function.update p₁ q (ax.partner (p₁ q))) *
            F (Function.update p₂ q (ax.partner (p₂ q)))
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [hreal_sum Finset.univ
        (fun p₂ t =>
          T p₁ p₂ *
            (if p₁ q = 0 ∨ p₁ q = ax.idx then 0
              else -Real.sin t * F p₁ +
                ax.sinSign (p₁ q) * Real.cos t *
                  F (Function.update p₁ q (ax.partner (p₁ q)))) *
            (if p₂ q = 0 ∨ p₂ q = ax.idx then 0
              else -Real.sin t * F p₂ +
                ax.sinSign (p₂ q) * Real.cos t *
                  F (Function.update p₂ q (ax.partner (p₂ q)))))
        (fun p₂ _ => hcont_t p₁ p₂), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [hterm_int p₁ p₂]
    by_cases h1 : p₁ q = 0 ∨ p₁ q = ax.idx <;> by_cases h2 : p₂ q = 0 ∨ p₂ q = ax.idx <;>
      simp [h1, h2]
  rw [hstep1]
  let peq : (Fin n → Fin 4) ≃ (Fin n → Fin 4) :=
    { toFun := fun p => Function.update p q (ax.partner (p q))
      invFun := fun p => Function.update p q (ax.partner (p q))
      left_inv := fun p => by
        funext i; by_cases hi : i = q
        · subst hi; simp [rotAxis_partner_invol]
        · simp [Function.update_of_ne hi]
      right_inv := fun p => by
        funext i; by_cases hi : i = q
        · subst hi; simp [rotAxis_partner_invol]
        · simp [Function.update_of_ne hi] }
  have hpart_orth : ∀ a : Fin 4, ¬(ax.partner a = 0 ∨ ax.partner a = ax.idx) ↔
      ¬(a = 0 ∨ a = ax.idx) := by
    intro a; cases ax <;> fin_cases a <;> simp [RotAxis.idx, RotAxis.partner]
  have hsum2 :
      (∑ p₁ : Fin n → Fin 4, ∑ p₂ : Fin n → Fin 4,
        if ¬(p₁ q = 0 ∨ p₁ q = ax.idx) ∧ ¬(p₂ q = 0 ∨ p₂ q = ax.idx) then
          (1 / 2) * (ax.sinSign (p₁ q) * ax.sinSign (p₂ q) * T p₁ p₂) *
            F (Function.update p₁ q (ax.partner (p₁ q))) *
            F (Function.update p₂ q (ax.partner (p₂ q)))
        else 0) =
      ∑ p₁ : Fin n → Fin 4, ∑ p₂ : Fin n → Fin 4,
        if ¬(p₁ q = 0 ∨ p₁ q = ax.idx) ∧ ¬(p₂ q = 0 ∨ p₂ q = ax.idx) then
          (1 / 2) * (ax.sinSign (p₁ q) * ax.sinSign (p₂ q) *
            T (Function.update p₁ q (ax.partner (p₁ q)))
              (Function.update p₂ q (ax.partner (p₂ q)))) * F p₁ * F p₂
        else 0 := by
    refine Fintype.sum_equiv peq _ _ fun p₁ => ?_
    refine Fintype.sum_equiv peq _ _ fun p₂ => ?_
    have h1 : peq p₁ = Function.update p₁ q (ax.partner (p₁ q)) := rfl
    have h2 : peq p₂ = Function.update p₂ q (ax.partner (p₂ q)) := rfl
    have h1inv : Function.update (peq p₁) q (ax.partner (peq p₁ q)) = p₁ := peq.left_inv p₁
    have h2inv : Function.update (peq p₂) q (ax.partner (peq p₂ q)) = p₂ := peq.left_inv p₂
    have hq1 : peq p₁ q = ax.partner (p₁ q) := by simp [peq]
    have hq2 : peq p₂ q = ax.partner (p₂ q) := by simp [peq]
    rw [h1inv, h2inv]
    simp only [hq1, hq2, hpart_orth, rotAxis_sinSign_partner, h1, h2]
    split_ifs <;> ring
  rw [hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  unfold derivRotPullback
  by_cases h1 : p₁ q = 0 ∨ p₁ q = ax.idx <;> by_cases h2 : p₂ q = 0 ∨ p₂ q = ax.idx <;>
    simp [h1, h2]
  ring

private theorem pqc_unitary_eq_of_count_zero' {n m : ℕ} (C : PQC n m) (k : Fin m)
    (h0 : C.paramCount k = 0) (θ : Fin m → ℝ) (t : ℝ) :
    C.unitary (Function.update θ k t) = C.unitary θ := by
  induction C with
  | nil => simp [PQC.unitary_nil]
  | cons g gs ih =>
    rw [PQC.paramCount_cons] at h0
    have hgn : g.param? ≠ some k := fun heq => by simp [heq] at h0
    have hgs0 : PQC.paramCount gs k = 0 := by simpa [hgn] using h0
    rw [PQC.unitary_cons, PQC.unitary_cons, ih hgs0]
    congr 1
    cases g with
    | rotX q p =>
      have hp : p ≠ k := fun h => hgn (by simp [h])
      simp [Function.update_of_ne hp]
    | rotZ q p =>
      have hp : p ≠ k := fun h => hgn (by simp [h])
      simp [Function.update_of_ne hp]
    | hadamard q => simp
    | cnot a b h => simp
    | fixedRotZ q φ => simp

private theorem realCostExpectation_append_rotAxis {n m : ℕ} (C : PQC n m)
    (ax : RotAxis) (q : Fin n) (k : Fin m) (p : Fin n → Fin 4)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    realCostExpectation ρ (pauliString p) ((C ++ ax.gadget q k).unitary θ : Matrix _ _ ℂ) =
      if p q = 0 ∨ p q = ax.idx then
        realCostExpectation ρ (pauliString p) (C.unitary θ : Matrix _ _ ℂ)
      else
        Real.cos (θ k) * realCostExpectation ρ (pauliString p) (C.unitary θ : Matrix _ _ ℂ) +
          ax.sinSign (p q) * Real.sin (θ k) *
            realCostExpectation ρ (pauliString (Function.update p q (ax.partner (p q))))
              (C.unitary θ : Matrix _ _ ℂ) := by
  rw [PQC.unitary_append, RotAxis.gadget_unitary]
  change realCostExpectation ρ (pauliString p)
    ((place (singleWire q) (ax.gate (θ k)) : Matrix _ _ ℂ) * (C.unitary θ : Matrix _ _ ℂ)) = _
  rw [realCostExpectation_mul_left, conj_pauliString_rotAxis]
  split_ifs
  · rfl
  · rw [realCostExpectation_eq, costExpectation_eq, Matrix.mul_add, Matrix.add_mul,
      Matrix.trace_add, Complex.add_re]
    have h1 : (ρ * (C.unitary θ : Matrix _ _ ℂ)ᴴ *
        (((Real.cos (θ k) : ℝ) : ℂ) • pauliString p) * (C.unitary θ : Matrix _ _ ℂ)).trace.re =
        Real.cos (θ k) * realCostExpectation ρ (pauliString p) (C.unitary θ : Matrix _ _ ℂ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, realCostExpectation_eq,
        costExpectation_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    have h2 : (ρ * (C.unitary θ : Matrix _ _ ℂ)ᴴ *
        (((ax.sinSign (p q) * Real.sin (θ k) : ℝ) : ℂ) •
          pauliString (Function.update p q (ax.partner (p q)))) *
        (C.unitary θ : Matrix _ _ ℂ)).trace.re =
        ax.sinSign (p q) * Real.sin (θ k) *
          realCostExpectation ρ (pauliString (Function.update p q (ax.partner (p q))))
            (C.unitary θ : Matrix _ _ ℂ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, realCostExpectation_eq,
        costExpectation_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    rw [h1, h2]

/-- **Undifferentiated rotation peeling for `circuit2CopyExpect`**:
integrating out an independent rotation `ax.gadget q k` at the output of `C` applies
`avgRotPullback ax q`. -/
theorem uniformExpect_circuit2CopyExpect_append_rot {n m : ℕ} (C : PQC n m)
    (ax : RotAxis) (q : Fin n) (k : Fin m) (hC0 : C.paramCount k = 0)
    (T : PauliPairTensor n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uniformExpect m (circuit2CopyExpect (C ++ ax.gadget q k) T ρ) =
      uniformExpect m (circuit2CopyExpect C (avgRotPullback ax q T) ρ) := by
  rw [uniformExpect_peel_coord (continuous_circuit2CopyExpect _ _ _) k]
  refine uniformExpect_congr fun θ => ?_
  simp_rw [circuit2CopyExpect_eq]
  have hstep : ∀ (t : ℝ) (p : Fin n → Fin 4),
      realCostExpectation ρ (pauliString p)
          ((C ++ ax.gadget q k).unitary (Function.update θ k t) : Matrix _ _ ℂ) =
        if p q = 0 ∨ p q = ax.idx then
          realCostExpectation ρ (pauliString p) (C.unitary θ : Matrix _ _ ℂ)
        else
          Real.cos t * realCostExpectation ρ (pauliString p) (C.unitary θ : Matrix _ _ ℂ) +
            ax.sinSign (p q) * Real.sin t *
              realCostExpectation ρ (pauliString (Function.update p q (ax.partner (p q))))
                (C.unitary θ : Matrix _ _ ℂ) := by
    intro t p
    rw [realCostExpectation_append_rotAxis, Function.update_self,
      pqc_unitary_eq_of_count_zero' C k hC0 θ t]
  simp_rw [hstep]
  refine (Eq.trans ?_ (integral_rot_pair_avg ax q T
    (fun p => realCostExpectation ρ (pauliString p) (C.unitary θ : Matrix _ _ ℂ)))).trans ?_
  · congr 1
  · refine Finset.sum_congr (by congr 1) fun _ _ => Finset.sum_congr (by congr 1) fun _ _ => rfl

/-- **Undifferentiated rotation peeling for `circuit2CopyDerivSq` (`k ≠ j`)**:
integrating out an independent non-differentiated rotation `ax.gadget q k` (`k ≠ j`) at the output
of `C` applies `avgRotPullback ax q`. -/
theorem uniformExpect_circuit2CopyDerivSq_append_rot_ne {n m : ℕ} (C : PQC n m)
    (ax : RotAxis) (q : Fin n) {k j : Fin m} (hkj : k ≠ j) (hC0 : C.paramCount k = 0)
    (hdist : (C ++ ax.gadget q k).DistinctParams)
    (T : PauliPairTensor n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uniformExpect m (circuit2CopyDerivSq (C ++ ax.gadget q k) j T ρ) =
      uniformExpect m (circuit2CopyDerivSq C j (avgRotPullback ax q T) ρ) := by
  rw [uniformExpect_peel_coord (continuous_circuit2CopyDerivSq _ hdist _ _ _) k]
  refine uniformExpect_congr fun θ => ?_
  simp_rw [circuit2CopyDerivSq_eq]
  have hstep : ∀ (t : ℝ) (p : Fin n → Fin 4),
      partialDeriv (fun φ => realCostExpectation ρ (pauliString p)
          ((C ++ ax.gadget q k).unitary φ : Matrix _ _ ℂ)) j (Function.update θ k t) =
        if p q = 0 ∨ p q = ax.idx then
          partialDeriv (fun φ => realCostExpectation ρ (pauliString p)
            (C.unitary φ : Matrix _ _ ℂ)) j θ
        else
          Real.cos t * partialDeriv (fun φ => realCostExpectation ρ (pauliString p)
              (C.unitary φ : Matrix _ _ ℂ)) j θ +
            ax.sinSign (p q) * Real.sin t *
              partialDeriv (fun φ => realCostExpectation ρ
                (pauliString (Function.update p q (ax.partner (p q))))
                (C.unitary φ : Matrix _ _ ℂ)) j θ := by
    intro t p
    have hcomm : ∀ s : ℝ, Function.update (Function.update θ k t) j s =
        Function.update (Function.update θ j s) k t := fun s =>
      Function.update_comm hkj t s θ
    rw [partialDeriv_eq, Function.update_of_ne hkj.symm]
    have hfn : (fun s => realCostExpectation ρ (pauliString p)
        ((C ++ ax.gadget q k).unitary (Function.update (Function.update θ k t) j s) :
          Matrix _ _ ℂ)) =
        fun s =>
          if p q = 0 ∨ p q = ax.idx then
            realCostExpectation ρ (pauliString p) (C.unitary (Function.update θ j s) : Matrix _ _ ℂ)
          else
            Real.cos t * realCostExpectation ρ (pauliString p)
                (C.unitary (Function.update θ j s) : Matrix _ _ ℂ) +
              ax.sinSign (p q) * Real.sin t *
                realCostExpectation ρ (pauliString (Function.update p q (ax.partner (p q))))
                  (C.unitary (Function.update θ j s) : Matrix _ _ ℂ) := by
      funext s
      rw [hcomm s, realCostExpectation_append_rotAxis, Function.update_self,
        pqc_unitary_eq_of_count_zero' C k hC0 (Function.update θ j s) t]
    rw [hfn]
    split_ifs
    · rw [partialDeriv_eq]
    · have hCdist : C.DistinctParams := by
        rw [PQC.distinctParams_iff]
        intro r
        have hr := PQC.distinctParams_apply hdist r
        have hle : C.paramCount r ≤ (C ++ ax.gadget q k).paramCount r := by
          rw [PQC.paramCount_append]; omega
        omega
      have hdiff : ∀ r : Fin n → Fin 4,
          DifferentiableAt ℝ (fun s => realCostExpectation ρ (pauliString r)
            (C.unitary (Function.update θ j s) : Matrix _ _ ℂ)) (θ j) := by
        intro r
        rcases pqc_realCostExpectation_trig C hCdist ρ (pauliString r) j θ with ⟨a, b, c, htr⟩
        rw [show (fun s => realCostExpectation ρ (pauliString r)
            (C.unitary (Function.update θ j s) : Matrix _ _ ℂ)) = _ from funext htr]
        exact (((Real.hasDerivAt_cos (θ j)).const_mul b).const_add a).add
          ((Real.hasDerivAt_sin (θ j)).const_mul c) |>.differentiableAt
      rw [deriv_fun_add ((hdiff p).const_mul _) ((hdiff _).const_mul _),
        deriv_const_mul_field, deriv_const_mul_field, partialDeriv_eq, partialDeriv_eq]
  simp_rw [hstep]
  refine (Eq.trans ?_ (integral_rot_pair_avg ax q T
    (fun p => partialDeriv (fun φ => realCostExpectation ρ (pauliString p)
      (C.unitary φ : Matrix _ _ ℂ)) j θ))).trans ?_
  · congr 1
  · refine Finset.sum_congr (by congr 1) fun _ _ => Finset.sum_congr (by congr 1) fun _ _ => rfl

/-- **Differentiated rotation peeling for `circuit2CopyDerivSq` (`k = j`)**:
integrating out the differentiated rotation `ax.gadget q j` at the output of `C` applies
`derivRotPullback ax q` and converts `circuit2CopyDerivSq` into `circuit2CopyExpect`! -/
theorem uniformExpect_circuit2CopyDerivSq_append_rot_eq {n m : ℕ} (C : PQC n m)
    (ax : RotAxis) (q : Fin n) (j : Fin m) (hC0 : C.paramCount j = 0)
    (hdist : (C ++ ax.gadget q j).DistinctParams)
    (T : PauliPairTensor n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    uniformExpect m (circuit2CopyDerivSq (C ++ ax.gadget q j) j T ρ) =
      uniformExpect m (circuit2CopyExpect C (derivRotPullback ax q T) ρ) := by
  rw [uniformExpect_peel_coord (continuous_circuit2CopyDerivSq _ hdist _ _ _) j]
  refine uniformExpect_congr fun θ => ?_
  simp_rw [circuit2CopyDerivSq_eq, circuit2CopyExpect_eq]
  have hstep : ∀ (t : ℝ) (p : Fin n → Fin 4),
      partialDeriv (fun φ => realCostExpectation ρ (pauliString p)
          ((C ++ ax.gadget q j).unitary φ : Matrix _ _ ℂ)) j (Function.update θ j t) =
        if p q = 0 ∨ p q = ax.idx then 0
        else
          -Real.sin t * realCostExpectation ρ (pauliString p) (C.unitary θ : Matrix _ _ ℂ) +
            ax.sinSign (p q) * Real.cos t *
              realCostExpectation ρ (pauliString (Function.update p q (ax.partner (p q))))
                (C.unitary θ : Matrix _ _ ℂ) := by
    intro t p
    rw [partialDeriv_eq, Function.update_self]
    have hfn : (fun s => realCostExpectation ρ (pauliString p)
        ((C ++ ax.gadget q j).unitary (Function.update (Function.update θ j t) j s) :
          Matrix _ _ ℂ)) =
        fun s =>
          if p q = 0 ∨ p q = ax.idx then
            realCostExpectation ρ (pauliString p) (C.unitary θ : Matrix _ _ ℂ)
          else
            Real.cos s * realCostExpectation ρ (pauliString p) (C.unitary θ : Matrix _ _ ℂ) +
              ax.sinSign (p q) * Real.sin s *
                realCostExpectation ρ (pauliString (Function.update p q (ax.partner (p q))))
                  (C.unitary θ : Matrix _ _ ℂ) := by
      funext s
      rw [Function.update_idem, realCostExpectation_append_rotAxis, Function.update_self,
        pqc_unitary_eq_of_count_zero' C j hC0 θ s]
    rw [hfn]
    split_ifs
    · exact deriv_const t _
    · have h1 := (Real.hasDerivAt_cos t).mul_const
        (realCostExpectation ρ (pauliString p) (C.unitary θ : Matrix _ _ ℂ))
      have h2 := ((Real.hasDerivAt_sin t).const_mul (ax.sinSign (p q))).mul_const
        (realCostExpectation ρ (pauliString (Function.update p q (ax.partner (p q))))
          (C.unitary θ : Matrix _ _ ℂ))
      exact (h1.add h2).deriv
  simp_rw [hstep]
  refine (Eq.trans ?_ (integral_rot_pair_deriv ax q T
    (fun p => realCostExpectation ρ (pauliString p) (C.unitary θ : Matrix _ _ ℂ)))).trans ?_
  · congr 1
  · refine Finset.sum_congr (by congr 1) fun _ _ => Finset.sum_congr (by congr 1) fun _ _ => rfl

/-! ### Appendix A Worked 2-Qubit Example (`main.tex:754-790`) -/

/-- The 2-qubit, 6-parameter circuit of Appendix A (`main.tex:761`):
`R_X(θ₀)₀, R_Z(θ₁)₀, R_X(θ₂)₁, R_Z(θ₃)₁, CZ(0, 1), R_X(θ₄)₀, R_Z(θ₅)₀`. -/
def appendixA_pqc : PQC 2 6 :=
  [.rotX 0 0, .rotZ 0 1, .rotX 1 2, .rotZ 1 3] ++
    czGadget 0 1 (by decide) ++
    [.rotX 0 4, .rotZ 0 5]

/-- `appendixA_pqc` satisfies Assumption 1(1). -/
theorem appendixA_pqc_isAssumptionOne : appendixA_pqc.IsAssumptionOne := by
  rw [PQC.isAssumptionOne_iff]
  intro g hg
  simp only [appendixA_pqc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((rfl | rfl | rfl | rfl) | hcz) | (rfl | rfl)
  · exact ParameterizedGate.isAssumptionOne_rotX _ _
  · exact ParameterizedGate.isAssumptionOne_rotZ _ _
  · exact ParameterizedGate.isAssumptionOne_rotX _ _
  · exact ParameterizedGate.isAssumptionOne_rotZ _ _
  · exact PQC.isAssumptionOne_iff.mp (czGadget_isAssumptionOne 0 1 (by decide)) g hcz
  · exact ParameterizedGate.isAssumptionOne_rotX _ _
  · exact ParameterizedGate.isAssumptionOne_rotZ _ _

/-- `appendixA_pqc` has distinct parameters (each `θ_j` appears once). -/
theorem appendixA_pqc_distinctParams : appendixA_pqc.DistinctParams := by
  rw [PQC.distinctParams_iff]
  intro j
  simp only [appendixA_pqc, PQC.paramCount_append, czGadget_paramCount, PQC.paramCount_cons,
    PQC.paramCount_nil, ParameterizedGate.param?_rotX, ParameterizedGate.param?_rotZ]
  fin_cases j <;> decide

/-- **Appendix A exact variance (`main.tex:789`)**:
for `H = X ⊗ X` on `|00⟩`, `Var(∂_{θ₀} ⟨X ⊗ X⟩) = (1 / 16) * (3 / 4) = 3 / 64`. -/
theorem appendixA_variance_eq :
    uniformVariance 6
      (fun θ => partialDeriv
        (fun φ => realCostExpectation (pureStateZero 2) (pauliString ![1, 1])
          (appendixA_pqc.unitary φ : Matrix _ _ ℂ)) 0 θ) = (1 / 16 : ℝ) * (3 / 4 : ℝ) := by
  rw [uniformVariance_pqc_eq_circuit2CopyDerivSq appendixA_pqc appendixA_pqc_distinctParams
    (pureStateZero 2) (pauliString_isHermitian ![1, 1]) 0]
  have houter : (pauliOuter fun p : Fin 2 → Fin 4 =>
      (pauliCoord (pauliString ![1, 1]) p).re) =
      pauliDiag (fun p : Fin 2 → Fin 4 => if p = ![1, 1] then 1 else 0) := by
    funext p₁ p₂
    rw [pauliOuter_apply, pauliDiag_apply]
    simp only [pauliCoord_pauliString]
    by_cases h1 : p₁ = ![1, 1] <;> by_cases h2 : p₂ = ![1, 1]
    · subst h1; subst h2; simp
    · subst h1; simp [Ne.symm h2]
    · subst h2; simp [h1, Ne.symm h1]
    · simp only [iff_false_intro (Ne.symm h1), iff_false_intro (Ne.symm h2), iff_false_intro h1,
        ↓reduceIte, Complex.zero_re, mul_zero, ite_self]
  rw [uniformExpect_congr fun θ => circuit2CopyDerivSq_congr_tensor _ _ (fun p q =>
    congrFun (congrFun houter p) q) _ θ]
  -- Peel gates from right to left!
  let c0 : PQC 2 6 := []
  let c1 : PQC 2 6 := c0 ++ RotAxis.X.gadget 0 0
  let c2 : PQC 2 6 := c1 ++ RotAxis.Z.gadget 0 1
  let c3 : PQC 2 6 := c2 ++ RotAxis.X.gadget 1 2
  let c4 : PQC 2 6 := c3 ++ RotAxis.Z.gadget 1 3
  let c5 : PQC 2 6 := c4 ++ czGadget 0 1 (by decide)
  let c6 : PQC 2 6 := c5 ++ RotAxis.X.gadget 0 4
  have hc7 : appendixA_pqc = c6 ++ RotAxis.Z.gadget 0 5 := by
    simp [appendixA_pqc, c6, c5, c4, c3, c2, c1, c0, RotAxis.gadget]
  have hdl : ∀ {A B : PQC 2 6}, (A ++ B).DistinctParams → A.DistinctParams := by
    intro A B hAB
    rw [PQC.distinctParams_iff]
    intro r
    have hr := PQC.distinctParams_apply hAB r
    rw [PQC.paramCount_append] at hr
    omega
  have hd7 : (c6 ++ RotAxis.Z.gadget 0 5).DistinctParams := hc7 ▸ appendixA_pqc_distinctParams
  have hd6 : c6.DistinctParams := hdl hd7
  have hd5 : c5.DistinctParams := hdl hd6
  have hd4 : c4.DistinctParams := hdl hd5
  have hd3 : c3.DistinctParams := hdl hd4
  have hd2 : c2.DistinctParams := hdl hd3
  have hd1 : c1.DistinctParams := hdl hd2
  have hc6_5 : c6.paramCount 5 = 0 := by
    simp [c6, c5, c4, c3, c2, c1, c0, RotAxis.gadget_paramCount, PQC.paramCount_append,
      czGadget_paramCount]
  have hc5_4 : c5.paramCount 4 = 0 := by
    simp [c5, c4, c3, c2, c1, c0, RotAxis.gadget_paramCount, PQC.paramCount_append,
      czGadget_paramCount]
  have hc3_3 : c3.paramCount 3 = 0 := by
    simp [c3, c2, c1, c0, RotAxis.gadget_paramCount, PQC.paramCount_append]
  have hc2_2 : c2.paramCount 2 = 0 := by
    simp [c2, c1, c0, RotAxis.gadget_paramCount, PQC.paramCount_append]
  have hc1_1 : c1.paramCount 1 = 0 := by
    simp [c1, c0, RotAxis.gadget_paramCount]
  have hc0_0 : c0.paramCount 0 = 0 := PQC.paramCount_nil 0
  rw [hc7,
    uniformExpect_circuit2CopyDerivSq_append_rot_ne c6 .Z 0 (by decide) hc6_5 hd7,
    avgRotPullback_pauliDiag,
    uniformExpect_circuit2CopyDerivSq_append_rot_ne c5 .X 0 (by decide) hc5_4 hd6,
    avgRotPullback_pauliDiag]
  rw [uniformExpect_congr fun θ => circuit2CopyDerivSq_append_czGadget c4 0 0 1 (by decide) _ _ θ,
    czPullback_pauliDiag 0 1 (by decide),
    uniformExpect_circuit2CopyDerivSq_append_rot_ne c3 .Z 1 (by decide) hc3_3 hd4,
    avgRotPullback_pauliDiag,
    uniformExpect_circuit2CopyDerivSq_append_rot_ne c2 .X 1 (by decide) hc2_2 hd3,
    avgRotPullback_pauliDiag,
    uniformExpect_circuit2CopyDerivSq_append_rot_ne c1 .Z 0 (by decide) hc1_1 hd2,
    avgRotPullback_pauliDiag,
    uniformExpect_circuit2CopyDerivSq_append_rot_eq c0 .X 0 0 hc0_0 hd1,
    derivRotPullback_pauliDiag]
  rw [uniformExpect_congr fun θ => circuit2CopyExpect_nil_diag _ _ θ, uniformExpect_const]
  -- Evaluate the finite sum over all 16 two-qubit Pauli strings!
  let e2 : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
    { toFun := fun p => (p 0, p 1)
      invFun := fun t => ![t.1, t.2]
      left_inv := fun p => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.sum_equiv e2 _ (fun t =>
      diagDerivRot .X 0
        (diagAvgRot .Z 0
          (diagAvgRot .X 1
            (diagAvgRot .Z 1
              (diagCzPullback 0 1
                (diagAvgRot .X 0
                  (diagAvgRot .Z 0 fun p => if p = ![1, 1] then 1 else 0)))))) ![t.1, t.2] *
      (pauliExpect (pureStateZero 2) ![t.1, t.2]) ^ 2)
    (fun p => by
      have hp : p = ![(e2 p).1, (e2 p).2] := funext fun i => by fin_cases i <;> rfl
      conv_lhs => rw [hp])]
  rw [Fintype.sum_prod_type]
  simp_rw [pauliExpect_pureStateZero]
  have hupd0 : ∀ a b c : Fin 4, Function.update ![a, b] (0 : Fin 2) c = ![c, b] := by
    intro a b c; funext i; fin_cases i <;> rfl
  have hupd1 : ∀ a b c : Fin 4, Function.update ![a, b] (1 : Fin 2) c = ![a, c] := by
    intro a b c; funext i; fin_cases i <;> rfl
  have heq2 : ∀ a b c d : Fin 4, (![a, b] : Fin 2 → Fin 4) = ![c, d] ↔ a = c ∧ b = d := by
    intro a b c d
    exact ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  simp only [Fin.sum_univ_four, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    diagDerivRot_apply, diagAvgRot_apply, diagCzPullback_apply, RotAxis.idx, RotAxis.partner,
    czPerm_one_left, czPerm_two_left, czPerm_three_left, hupd0, hupd1, heq2,
    Fin.reduceEq, and_self, and_false, false_and, or_self, or_false, or_true, ↓reduceIte]
  norm_num

end Papers.arxiv_2102_01828
