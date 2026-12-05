module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Yuan Huang, Richard Kueng, John
   Preskill, "Efficient estimation of Pauli observables by derandomization", arXiv:2103.07510,
   https://arxiv.org/abs/2103.07510, DOI: https://doi.org/10.1103/PhysRevLett.127.030503.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Derandomized Pauli Observable Estimation

This module defines the core mathematical objects of Huang, Kueng, and Preskill,
*Efficient estimation of Pauli observables by derandomization* (`arXiv:2103.07510`), Section 2
(`\label{sec:stat}`), Section 3 (`\label{sec:random}`), and Appendix B.2:

## Main definitions

* `Papers.«arxiv-2103.07510».PauliBasis`: single-qubit Pauli measurement bases `{X, Y, Z}`.
* `Papers.«arxiv-2103.07510».SinglePauli`: single-qubit Pauli observable labels `{I, X, Y, Z}`.
* `Papers.«arxiv-2103.07510».PauliObservable`: $n$-qubit Pauli observable strings
  `Fin n → SinglePauli`.
* `Papers.«arxiv-2103.07510».PauliMeasurement`: $n$-qubit Pauli measurement settings
  `Fin n → PauliBasis`.
* `Papers.«arxiv-2103.07510».pauliObservableOp` and
  `Papers.«arxiv-2103.07510».pauliObservableMatrix`: canonical multi-qubit Pauli operators via
  `InformationTheory.Coding.PauliOp` and their computational-basis complex matrices.
* `Papers.«arxiv-2103.07510».pauliExpectation`: exact expectation value
  `ω(ρ) = Re(tr(O_o ρ))` (Eq. (1)).
* `Papers.«arxiv-2103.07510».SinglePauli.hits` and
  `Papers.«arxiv-2103.07510».PauliObservable.hits`: compatibility relation `o ⊳ p`.
* `Papers.«arxiv-2103.07510».PauliObservable.weight` and
  `Papers.«arxiv-2103.07510».PauliObservable.suffixWeight`: Pauli weight `w(o)` and suffix
  weight `w_{¬k}(o)`.
* `Papers.«arxiv-2103.07510».hittingCount`: hitting count `h(o; P)`.
* `Papers.«arxiv-2103.07510».confBound`: confidence bound `Conf_ε(O; P)` (Eq. (3)).

## Main results

* `Papers.«arxiv-2103.07510».pauliObservableMatrix_isHermitian`,
  `Papers.«arxiv-2103.07510».pauliObservableMatrix_mul_self`: every Pauli observable matrix is
  Hermitian and involutive (`O^2 = 1`).
* `Papers.«arxiv-2103.07510».ofReal_pauliExpectation`: for any Hermitian state `ρ`,
  `tr(O_o ρ)` is real and equals `pauliExpectation o ρ`.
* `Papers.«arxiv-2103.07510».confBound_eq_sum_prod_one_sub_nu`: multiplicative factorization of
  the confidence bound (Appendix B.2, Eq. (635)–(641)).
-/

public section

namespace Papers.arxiv_2103_07510

open Finset Matrix InformationTheory.Coding
open scoped BigOperators

/-! ### Single-qubit Pauli measurement bases and observable labels -/

/-- A single-qubit Pauli measurement basis in `{X, Y, Z}`. -/
inductive PauliBasis : Type
  /-- Pauli `X` measurement basis. -/
  | X
  /-- Pauli `Y` measurement basis. -/
  | Y
  /-- Pauli `Z` measurement basis. -/
  | Z
  deriving DecidableEq, Repr

/-- A single-qubit Pauli observable label in `{I, X, Y, Z}`. -/
inductive SinglePauli : Type
  /-- Single-qubit identity `I`. -/
  | I
  /-- Single-qubit Pauli `X`. -/
  | X
  /-- Single-qubit Pauli `Y`. -/
  | Y
  /-- Single-qubit Pauli `Z`. -/
  | Z
  deriving DecidableEq, Repr

namespace PauliBasis

/-- Canonical enumeration of `{X, Y, Z}` via `Fin 3`. -/
@[expose]
def equivFin3 : PauliBasis ≃ Fin 3 where
  toFun
    | .X => 0
    | .Y => 1
    | .Z => 2
  invFun
    | ⟨0, _⟩ => .X
    | ⟨1, _⟩ => .Y
    | ⟨2, _⟩ => .Z
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype PauliBasis :=
  Fintype.ofEquiv (Fin 3) equivFin3.symm

instance instNonempty : Nonempty PauliBasis := ⟨.X⟩

/-- There are exactly three single-qubit Pauli measurement bases. -/
@[simp]
theorem card : Fintype.card PauliBasis = 3 := by
  rw [Fintype.card_congr equivFin3, Fintype.card_fin]

/-- Sum over all three Pauli bases expands into `X`, `Y`, and `Z`. -/
theorem sum_univ {α : Type*} [AddCommMonoid α] (f : PauliBasis → α) :
    ∑ b : PauliBasis, f b = f .X + f .Y + f .Z := by
  rw [← equivFin3.symm.sum_comp, Fin.sum_univ_three]
  rfl

/-- Inclusion of a measurement basis `{X, Y, Z}` into `{I, X, Y, Z}`. -/
@[expose]
def toSinglePauli : PauliBasis → SinglePauli
  | .X => .X
  | .Y => .Y
  | .Z => .Z

@[simp]
theorem toSinglePauli_X : PauliBasis.X.toSinglePauli = .X := rfl

@[simp]
theorem toSinglePauli_Y : PauliBasis.Y.toSinglePauli = .Y := rfl

@[simp]
theorem toSinglePauli_Z : PauliBasis.Z.toSinglePauli = .Z := rfl

@[simp]
theorem toSinglePauli_ne_I (b : PauliBasis) : b.toSinglePauli ≠ .I := by
  cases b <;> decide

theorem toSinglePauli_injective : Function.Injective toSinglePauli := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

@[simp]
theorem toSinglePauli_inj {a b : PauliBasis} : a.toSinglePauli = b.toSinglePauli ↔ a = b :=
  toSinglePauli_injective.eq_iff

end PauliBasis

namespace SinglePauli

/-- Canonical enumeration of `{I, X, Y, Z}` via `Fin 4`. -/
@[expose]
def equivFin4 : SinglePauli ≃ Fin 4 where
  toFun
    | .I => 0
    | .X => 1
    | .Y => 2
    | .Z => 3
  invFun
    | ⟨0, _⟩ => .I
    | ⟨1, _⟩ => .X
    | ⟨2, _⟩ => .Y
    | ⟨3, _⟩ => .Z
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype SinglePauli :=
  Fintype.ofEquiv (Fin 4) equivFin4.symm

instance instNonempty : Nonempty SinglePauli := ⟨.I⟩

/-- Binary symplectic encoding `(x, z) ∈ ZMod 2 × ZMod 2` of a single-qubit Pauli label, matching
`InformationTheory.Coding.PauliOp.ofLocalFactors`: `I ↦ (0, 0)`, `X ↦ (1, 0)`, `Z ↦ (0, 1)`,
`Y ↦ (1, 1)` (representing `i X Z = Y`). -/
@[expose]
def toSymplectic : SinglePauli → ZMod 2 × ZMod 2
  | .I => (0, 0)
  | .X => (1, 0)
  | .Y => (1, 1)
  | .Z => (0, 1)

@[simp]
theorem toSymplectic_I : SinglePauli.I.toSymplectic = (0, 0) := rfl

@[simp]
theorem toSymplectic_X : SinglePauli.X.toSymplectic = (1, 0) := rfl

@[simp]
theorem toSymplectic_Y : SinglePauli.Y.toSymplectic = (1, 1) := rfl

@[simp]
theorem toSymplectic_Z : SinglePauli.Z.toSymplectic = (0, 1) := rfl

theorem toSymplectic_eq_zero_iff (s : SinglePauli) : s.toSymplectic = 0 ↔ s = .I := by
  cases s <;> decide

/-- Single-qubit compatibility `s ⊳ b`: measurement basis `b` hits observable label `s` iff
`s = I` or `s = b`. -/
@[expose]
def hits (s : SinglePauli) (b : PauliBasis) : Prop :=
  s = .I ∨ s = b.toSinglePauli

instance instDecidableHits (s : SinglePauli) (b : PauliBasis) : Decidable (s.hits b) :=
  inferInstanceAs (Decidable (s = .I ∨ s = b.toSinglePauli))

@[simp]
theorem hits_I (b : PauliBasis) : SinglePauli.I.hits b :=
  Or.inl rfl

@[simp]
theorem hits_X (b : PauliBasis) : SinglePauli.X.hits b ↔ b = .X := by
  cases b <;> decide

@[simp]
theorem hits_Y (b : PauliBasis) : SinglePauli.Y.hits b ↔ b = .Y := by
  cases b <;> decide

@[simp]
theorem hits_Z (b : PauliBasis) : SinglePauli.Z.hits b ↔ b = .Z := by
  cases b <;> decide

@[simp]
theorem hits_toSinglePauli (a b : PauliBasis) : a.toSinglePauli.hits b ↔ a = b := by
  simp [hits]

/-- Indicator value `1` if `s ⊳ b`, else `0`, as a real number. -/
def hitIndicator (s : SinglePauli) (b : PauliBasis) : ℝ :=
  if s.hits b then 1 else 0

theorem hitIndicator_eq_ite (s : SinglePauli) (b : PauliBasis) :
    s.hitIndicator b = if s.hits b then 1 else 0 := by
  rfl

@[simp]
theorem hitIndicator_of_hits {s : SinglePauli} {b : PauliBasis} (h : s.hits b) :
    s.hitIndicator b = 1 := by
  simp [hitIndicator, h]

@[simp]
theorem hitIndicator_of_not_hits {s : SinglePauli} {b : PauliBasis} (h : ¬ s.hits b) :
    s.hitIndicator b = 0 := by
  simp [hitIndicator, h]

theorem hitIndicator_I (b : PauliBasis) : SinglePauli.I.hitIndicator b = 1 := by
  simp [hitIndicator]

/-- Averaging the single-qubit hit indicator over `b ∈ {X, Y, Z}` yields `1` if `s = I` and
`1 / 3` otherwise (Appendix B.2, Eq. (650)–(658)). -/
theorem sum_hitIndicator (s : SinglePauli) :
    ∑ b : PauliBasis, s.hitIndicator b = if s = .I then 3 else 1 := by
  rw [PauliBasis.sum_univ]
  cases s <;> norm_num [hitIndicator, hits]

/-- Single-qubit `2 × 2` complex Pauli matrix indexed by `ZMod 2`. -/
noncomputable def toMatrix (s : SinglePauli) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  match s with
  | .I => 1
  | .X => Matrix.of fun u v ↦ if u = v + 1 then 1 else 0
  | .Y => Matrix.of fun u v ↦ if u = v + 1 then Complex.I * (-1 : ℂ) ^ v.val else 0
  | .Z => Matrix.of fun u v ↦ if u = v then (-1 : ℂ) ^ v.val else 0

@[simp]
theorem toMatrix_I : SinglePauli.I.toMatrix = 1 := by rfl

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- Every single-qubit Pauli matrix agrees with the 1-qubit `PauliOp.toMatrix`. -/
theorem toMatrix_apply (s : SinglePauli) (u v : ZMod 2) :
    s.toMatrix u v =
      if u = v + s.toSymplectic.1 then
        Complex.I ^ (s.toSymplectic.1 * s.toSymplectic.2).val *
          (-1 : ℂ) ^ (s.toSymplectic.2 * v).val
      else 0 := by
  cases s <;> rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [toMatrix, toSymplectic, zmod2_val_one, zmod2_one_add_one]

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem toMatrix_isHermitian (s : SinglePauli) : s.toMatrix.IsHermitian := by
  ext u v
  cases s <;> rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [toMatrix, Matrix.conjTranspose_apply, zmod2_val_one, zmod2_one_add_one]

/-- Every single-qubit Pauli matrix squares to the identity. -/
theorem toMatrix_mul_self (s : SinglePauli) : s.toMatrix * s.toMatrix = 1 := by
  ext u v
  cases s <;> rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [toMatrix, Matrix.mul_apply, Matrix.one_apply, zmod2_val_one, zmod2_one_add_one]

end SinglePauli

/-! ### Multi-qubit Pauli observables, measurements, states, and expectations -/

/-- An $n$-qubit Pauli observable string `o ∈ {I, X, Y, Z}^n`. -/
abbrev PauliObservable (n : ℕ) : Type := Fin n → SinglePauli

/-- An $n$-qubit full-weight Pauli measurement setting `p ∈ {X, Y, Z}^n`. -/
abbrev PauliMeasurement (n : ℕ) : Type := Fin n → PauliBasis

/-- An $n$-qubit computational-basis complex matrix (carrier for density matrices and
observables, matching `InformationTheory.Coding.PauliOp` and `Cslib.Quantum.IsDensityMatrix`). -/
abbrev QubitMatrix (n : ℕ) : Type :=
  Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ

/-- Cardinality of the set of $n$-qubit Pauli measurements is `3 ^ n`. -/
theorem card_pauliMeasurement (n : ℕ) : Fintype.card (PauliMeasurement n) = 3 ^ n := by
  simp [PauliMeasurement]

/-- Cardinality of a collection of `M` $n$-qubit Pauli measurements is `3 ^ (n * M)`. -/
theorem card_pauliProtocol (n M : ℕ) :
    Fintype.card (Fin M → PauliMeasurement n) = 3 ^ (n * M) := by
  simp [pow_mul]

/-- The canonical `InformationTheory.Coding.PauliOp (Fin n)` associated to `o : PauliObservable n`:
`O_o = σ_{o[0]} ⊗ ⋯ ⊗ σ_{o[n-1]}` with global phase `+1`. -/
noncomputable def pauliObservableOp {n : ℕ} (o : PauliObservable n) : PauliOp (Fin n) :=
  PauliOp.ofLocalFactors 0 (fun j ↦ (o j).toSymplectic)

/-- The computational-basis `(2^n) × (2^n)` complex matrix `O_o` of a Pauli observable `o`. -/
noncomputable def pauliObservableMatrix {n : ℕ} (o : PauliObservable n) : QubitMatrix n :=
  (pauliObservableOp o).toMatrix

/-- Tensor-product formula for `pauliObservableMatrix`: its `(u, v)` entry is the product of the
single-qubit Pauli matrix entries across all qubits `j : Fin n`. -/
theorem pauliObservableMatrix_apply {n : ℕ} (o : PauliObservable n) (u v : Fin n → ZMod 2) :
    pauliObservableMatrix o u v = ∏ j : Fin n, (o j).toMatrix (u j) (v j) := by
  have hI_mod : ∀ k : ℕ, (Complex.I : ℂ) ^ k = Complex.I ^ (k % 4) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 4]
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have hI_zmod : ∀ s : Finset (Fin n),
      (∏ j ∈ s, (Complex.I : ℂ) ^ ((o j).toSymplectic.1 * (o j).toSymplectic.2).val) =
        Complex.I ^
          (∑ j ∈ s, (((o j).toSymplectic.1 * (o j).toSymplectic.2).val : ZMod 4)).val := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, ← pow_add,
        hI_mod (_ + _), hI_mod (ZMod.val _)]
      congr 1
      have hval : ((((o a).toSymplectic.1 * (o a).toSymplectic.2).val : ZMod 4) +
          ∑ j ∈ t, (((o j).toSymplectic.1 * (o j).toSymplectic.2).val : ZMod 4)).val =
        ((((o a).toSymplectic.1 * (o a).toSymplectic.2).val : ZMod 4).val +
          (∑ j ∈ t, (((o j).toSymplectic.1 * (o j).toSymplectic.2).val : ZMod 4)).val) % 4 :=
        ZMod.val_add _ _
      have ha_lt : ((o a).toSymplectic.1 * (o a).toSymplectic.2).val < 4 :=
        lt_trans (ZMod.val_lt _) (by decide)
      rw [hval, ZMod.val_natCast_of_lt ha_lt, Nat.mod_mod]
  rw [pauliObservableMatrix, pauliObservableOp, PauliOp.toMatrix_apply,
    PauliOp.ofLocalFactors_def]
  simp only [zero_add]
  by_cases huv : u = v + fun j ↦ (o j).toSymplectic.1
  · simp only [huv, ite_true]
    have hcoord : ∀ j : Fin n, (v + fun j ↦ (o j).toSymplectic.1) j = v j + (o j).toSymplectic.1 :=
      fun _ ↦ rfl
    simp_rw [SinglePauli.toMatrix_apply, hcoord, ite_true, Finset.prod_mul_distrib, hI_zmod]
  · simp only [huv, ite_false]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, u j₀ ≠ v j₀ + (o j₀).toSymplectic.1 := by
      by_contra hall
      push Not at hall
      exact huv (funext hall)
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp [SinglePauli.toMatrix_apply, hj₀]

/-- Every multi-qubit Pauli observable matrix squares to the identity: `O_o * O_o = 1`. -/
theorem pauliObservableMatrix_mul_self {n : ℕ} (o : PauliObservable n) :
    pauliObservableMatrix o * pauliObservableMatrix o = 1 := by
  rw [pauliObservableMatrix, ← PauliOp.toMatrix_mul, pauliObservableOp,
    PauliOp.ofLocalFactors_zero_mul_self, PauliOp.toMatrix_one]

/-- Every multi-qubit Pauli observable matrix is Hermitian: `O_oᴴ = O_o`. -/
theorem pauliObservableMatrix_isHermitian {n : ℕ} (o : PauliObservable n) :
    (pauliObservableMatrix o).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, pauliObservableMatrix_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact congrFun₂ (o j).toMatrix_isHermitian (u j) (v j)

/-- Exact Pauli expectation value `ω(ρ) = Re(tr(O_o ρ))` (Eq. (1)). For any Hermitian matrix `ρ`
(in particular any density matrix), `tr(O_o ρ)` is real and equals `pauliExpectation o ρ`. -/
noncomputable def pauliExpectation {n : ℕ} (o : PauliObservable n) (ρ : QubitMatrix n) : ℝ :=
  (pauliObservableMatrix o * ρ).trace.re

theorem pauliExpectation_eq_re_trace {n : ℕ} (o : PauliObservable n) (ρ : QubitMatrix n) :
    pauliExpectation o ρ = (pauliObservableMatrix o * ρ).trace.re := by
  rfl

/-- For any Hermitian matrix `ρ`, the trace `tr(O_o ρ)` is real and equals
`(pauliExpectation o ρ : ℂ)`. -/
theorem ofReal_pauliExpectation {n : ℕ} (o : PauliObservable n) {ρ : QubitMatrix n}
    (hρ : ρ.IsHermitian) :
    (pauliExpectation o ρ : ℂ) = (pauliObservableMatrix o * ρ).trace := by
  have hstar : star (pauliObservableMatrix o * ρ).trace = (pauliObservableMatrix o * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq,
      (pauliObservableMatrix_isHermitian o).eq, Matrix.trace_mul_comm]
  apply Complex.ext
  · simp [pauliExpectation]
  · simp only [Complex.ofReal_im]
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith

/-! ### Compatibility (`o ⊳ p`), Pauli weight, hitting count, and confidence bound -/

namespace PauliObservable

/-- Multi-qubit compatibility `o ⊳ p`: measurement `p` hits observable `o` iff every qubit label
of `o` is compatible with the corresponding basis of `p`. -/
@[expose]
def hits {n : ℕ} (o : PauliObservable n) (p : PauliMeasurement n) : Prop :=
  ∀ j : Fin n, (o j).hits (p j)

instance instDecidableHits {n : ℕ} (o : PauliObservable n) (p : PauliMeasurement n) :
    Decidable (o.hits p) :=
  Fintype.decidableForallFintype

/-- Real indicator `1{o ⊳ p}`. -/
def hitIndicator {n : ℕ} (o : PauliObservable n) (p : PauliMeasurement n) : ℝ :=
  if o.hits p then 1 else 0

theorem hitIndicator_eq_ite {n : ℕ} (o : PauliObservable n) (p : PauliMeasurement n) :
    o.hitIndicator p = if o.hits p then 1 else 0 := by
  rfl

@[simp]
theorem hitIndicator_of_hits {n : ℕ} {o : PauliObservable n} {p : PauliMeasurement n}
    (h : o.hits p) : o.hitIndicator p = 1 := by
  simp [hitIndicator, h]

@[simp]
theorem hitIndicator_of_not_hits {n : ℕ} {o : PauliObservable n} {p : PauliMeasurement n}
    (h : ¬ o.hits p) : o.hitIndicator p = 0 := by
  simp [hitIndicator, h]

/-- Product decomposition of the multi-qubit hit indicator (Appendix B.2, Eq. (645)):
`1{o ⊳ p} = ∏_{j=0}^{n-1} 1{o[j] ⊳ p[j]}`. -/
theorem hitIndicator_eq_prod {n : ℕ} (o : PauliObservable n) (p : PauliMeasurement n) :
    o.hitIndicator p = ∏ j : Fin n, (o j).hitIndicator (p j) := by
  by_cases h : o.hits p
  · rw [hitIndicator_of_hits h]
    symm
    exact Finset.prod_eq_one fun j _ ↦ SinglePauli.hitIndicator_of_hits (h j)
  · rw [hitIndicator_of_not_hits h]
    simp only [hits, not_forall] at h
    obtain ⟨j₀, hj₀⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (SinglePauli.hitIndicator_of_not_hits hj₀)

/-- Support of a Pauli observable: qubits where `o j ≠ I`. -/
def support {n : ℕ} (o : PauliObservable n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ o j ≠ .I

theorem support_eq_filter {n : ℕ} (o : PauliObservable n) :
    o.support = Finset.univ.filter fun j ↦ o j ≠ .I := by
  rfl

@[simp]
theorem mem_support_iff {n : ℕ} {o : PauliObservable n} {j : Fin n} :
    j ∈ o.support ↔ o j ≠ .I := by
  simp [support]

/-- Pauli weight `w(o)`: the number of qubits on which `o` acts nontrivially. -/
def weight {n : ℕ} (o : PauliObservable n) : ℕ :=
  o.support.card

theorem weight_eq_card_support {n : ℕ} (o : PauliObservable n) :
    o.weight = o.support.card := by
  rfl

/-- The Pauli weight of `o` agrees with `InformationTheory.Coding.PauliOp.weight`. -/
theorem weight_eq_pauliOp_weight {n : ℕ} (o : PauliObservable n) :
    o.weight = (pauliObservableOp o).weight := by
  rw [weight, PauliOp.weight_def]
  congr 1
  ext j
  rw [mem_support_iff, PauliOp.mem_support_iff_symplecticVec_ne_zero, pauliObservableOp,
    PauliOp.symplecticVec_ofLocalFactors]
  exact (SinglePauli.toSymplectic_eq_zero_iff (o j)).not.symm

theorem weight_le {n : ℕ} (o : PauliObservable n) : o.weight ≤ n := by
  simpa [weight] using Finset.card_le_univ o.support

/-- Suffix weight `w_{¬k}(o)`: the number of qubits `j ≥ k` on which `o` acts nontrivially
(Eq. (364)). -/
def suffixWeight {n : ℕ} (o : PauliObservable n) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val ∧ o j ≠ .I).card

/-- At `k = 0`, the suffix weight equals the full weight `w(o)` (Eq. (674)). -/
@[simp]
theorem suffixWeight_zero {n : ℕ} (o : PauliObservable n) : o.suffixWeight 0 = o.weight := by
  simp [suffixWeight, weight, support]

/-- At `k ≥ n`, the suffix weight is `0`. -/
theorem suffixWeight_of_le {n k : ℕ} (o : PauliObservable n) (hk : n ≤ k) :
    o.suffixWeight k = 0 := by
  rw [suffixWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  omega

@[simp]
theorem suffixWeight_self {n : ℕ} (o : PauliObservable n) : o.suffixWeight n = 0 :=
  o.suffixWeight_of_le le_rfl

/-- Recurrence relating `w_{¬k}(o)` and `w_{¬(k+1)}(o)` for `k < n`. -/
theorem suffixWeight_eq_succ {n : ℕ} (o : PauliObservable n) (k : Fin n) :
    o.suffixWeight k.val = o.suffixWeight (k.val + 1) + if o k ≠ .I then 1 else 0 := by
  let S := Finset.univ.filter fun j : Fin n ↦ k.val + 1 ≤ j.val ∧ o j ≠ .I
  have hk_not : k ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  split_ifs with hok
  · rw [suffixWeight, suffixWeight]
    have heq : (Finset.univ.filter fun j : Fin n ↦ k.val ≤ j.val ∧ o j ≠ .I) = insert k S := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hge, hne⟩
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact Or.inl (Fin.ext heq.symm)
        · exact Or.inr ⟨hlt, hne⟩
      · rintro (rfl | ⟨hgt, hne⟩)
        · exact ⟨le_rfl, hok⟩
        · exact ⟨Nat.le_of_succ_le hgt, hne⟩
    rw [heq, Finset.card_insert_of_notMem hk_not]
  · rw [add_zero, suffixWeight, suffixWeight]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hge, hne⟩
      refine ⟨?_, hne⟩
      have hjne : j ≠ k := fun h ↦ hne (h ▸ not_not.mp hok)
      have : j.val ≠ k.val := fun h ↦ hjne (Fin.ext h)
      omega
    · intro ⟨hgt, hne⟩
      exact ⟨Nat.le_of_succ_le hgt, hne⟩

/-- The `3`-power factor relation across one qubit step `k → k + 1`. -/
theorem three_inv_pow_suffixWeight_step {n : ℕ} (o : PauliObservable n) (k : Fin n) :
    (∑ b : PauliBasis, (o k).hitIndicator b) / 3 *
        ((3 : ℝ) ^ o.suffixWeight (k.val + 1))⁻¹ =
      ((3 : ℝ) ^ o.suffixWeight k.val)⁻¹ := by
  rw [SinglePauli.sum_hitIndicator, o.suffixWeight_eq_succ k]
  by_cases hok : o k = .I
  · simp [hok]
  · simp only [hok, ite_false, ne_eq, not_false_eq_true, ite_true, pow_succ, mul_inv]
    ring

end PauliObservable

/-- Hitting count `h(o; P) = ∑_{m=1}^M 1{o ⊳ p_m}` (Section 2, Eq. (150)). -/
def hittingCount {n M : ℕ} (o : PauliObservable n) (P : Fin M → PauliMeasurement n) : ℕ :=
  (Finset.univ.filter fun m : Fin M ↦ o.hits (P m)).card

theorem hittingCount_eq_card_filter {n M : ℕ} (o : PauliObservable n)
    (P : Fin M → PauliMeasurement n) :
    hittingCount o P = (Finset.univ.filter fun m : Fin M ↦ o.hits (P m)).card := by
  rfl

theorem hittingCount_le {n M : ℕ} (o : PauliObservable n) (P : Fin M → PauliMeasurement n) :
    hittingCount o P ≤ M := by
  simpa [hittingCount] using Finset.card_le_univ (Finset.univ.filter fun m : Fin M ↦ o.hits (P m))

theorem natCast_hittingCount {n M : ℕ} (o : PauliObservable n) (P : Fin M → PauliMeasurement n) :
    (hittingCount o P : ℝ) = ∑ m : Fin M, o.hitIndicator (P m) := by
  simp only [hittingCount, PauliObservable.hitIndicator, Finset.sum_boole]

/-- The exponential step parameter `ν(ε) = 1 - exp(-ε² / 2)` (Eq. (196)). -/
noncomputable def nuParam (ε : ℝ) : ℝ :=
  1 - Real.exp (-(ε ^ 2 / 2))

theorem nuParam_nonneg (ε : ℝ) : 0 ≤ nuParam ε := by
  rw [nuParam, sub_nonneg]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem nuParam_pos {ε : ℝ} (hε : ε ≠ 0) : 0 < nuParam ε := by
  rw [nuParam, sub_pos, Real.exp_lt_one_iff]
  have hsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  linarith

theorem nuParam_lt_one (ε : ℝ) : nuParam ε < 1 := by
  rw [nuParam]
  linarith [Real.exp_pos (-(ε ^ 2 / 2))]

/-- For `0 ≤ ε ≤ √2` (in particular all `ε ∈ (0, 1)`), `nuParam ε ≥ ε² / 4`. -/
theorem quarter_sq_le_nuParam {ε : ℝ} (hε : ε ^ 2 ≤ 2) : ε ^ 2 / 4 ≤ nuParam ε := by
  set x : ℝ := ε ^ 2 / 2 with hx_def
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by linarith
  have hexp : 1 + x ≤ Real.exp x := by
    linarith [Real.add_one_le_exp x]
  have hpos : 0 < 1 + x := by linarith
  have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos hexp
  have halg : (1 + x)⁻¹ ≤ 1 - x / 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  have hhalf : ε ^ 2 / 4 = x / 2 := by rw [hx_def]; ring
  rw [nuParam, hhalf]
  linarith

/-- Single-factor identity `exp(-ε²/2 * 1{o ⊳ p}) = 1 - ν(ε) * 1{o ⊳ p}` (Appendix B.2,
Eq. (638)–(640)). -/
theorem exp_neg_half_sq_mul_hitIndicator {n : ℕ} (ε : ℝ) (o : PauliObservable n)
    (p : PauliMeasurement n) :
    Real.exp (-(ε ^ 2 / 2) * o.hitIndicator p) = 1 - nuParam ε * o.hitIndicator p := by
  by_cases h : o.hits p
  · simp [h, nuParam]
  · simp [h]

/-- Confidence bound `Conf_ε(O; P) = ∑_{ℓ=1}^L exp(-ε²/2 * h(o_ℓ; P))` (Section 2, Eq. (3),
`\label{eq:confidence-bound}`). -/
noncomputable def confBound {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (P : Fin M → PauliMeasurement n) : ℝ :=
  ∑ l : Fin L, Real.exp (-(ε ^ 2 / 2) * (hittingCount (O l) P : ℝ))

theorem confBound_eq_sum_exp {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (P : Fin M → PauliMeasurement n) :
    confBound ε O P = ∑ l : Fin L, Real.exp (-(ε ^ 2 / 2) * (hittingCount (O l) P : ℝ)) := by
  rfl

theorem confBound_nonneg {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (P : Fin M → PauliMeasurement n) :
    0 ≤ confBound ε O P :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- Multiplicative expansion of the confidence bound (Appendix B.2, Eq. (635)–(641)):
`Conf_ε(O; P) = ∑_ℓ ∏_m (1 - ν(ε) * 1{o_ℓ ⊳ p_m})`. -/
theorem confBound_eq_sum_prod_one_sub_nu {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (P : Fin M → PauliMeasurement n) :
    confBound ε O P = ∑ l : Fin L, ∏ m : Fin M, (1 - nuParam ε * (O l).hitIndicator (P m)) := by
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [natCast_hittingCount, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun m _ ↦ exp_neg_half_sq_mul_hitIndicator ε (O l) (P m)

/-- Maximum Pauli weight among a collection of observables (equals `0` if `L = 0`). -/
def maxWeight {n L : ℕ} (O : Fin L → PauliObservable n) : ℕ :=
  Finset.univ.sup fun l : Fin L ↦ (O l).weight

theorem weight_le_maxWeight {n L : ℕ} (O : Fin L → PauliObservable n) (l : Fin L) :
    (O l).weight ≤ maxWeight O :=
  Finset.le_sup (f := fun l ↦ (O l).weight) (Finset.mem_univ l)

theorem maxWeight_le {n L w : ℕ} {O : Fin L → PauliObservable n}
    (h : ∀ l : Fin L, (O l).weight ≤ w) : maxWeight O ≤ w :=
  Finset.sup_le fun l _ ↦ h l

/-- Compatibility examples from Section 2 (line 140 of `main.tex`):
`[X, I], [I, X], [X, X] ⊳ [X, X]` while `[Z, I], [I, Z], [Z, Z] ¬⊳ [X, X]`. -/
theorem section2_compatibility_examples :
    PauliObservable.hits ![.X, .I] ![.X, .X] ∧
    PauliObservable.hits ![.I, .X] ![.X, .X] ∧
    PauliObservable.hits ![.X, .X] ![.X, .X] ∧
    ¬ PauliObservable.hits ![.Z, .I] ![.X, .X] ∧
    ¬ PauliObservable.hits ![.I, .Z] ![.X, .X] ∧
    ¬ PauliObservable.hits ![.Z, .Z] ![.X, .X] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [SinglePauli.hits]
  · intro j; fin_cases j <;> simp [SinglePauli.hits]
  · intro j; fin_cases j <;> simp [SinglePauli.hits]
  · intro h; have h0 := h 0; simp [SinglePauli.hits] at h0
  · intro h; have h1 := h 1; simp [SinglePauli.hits] at h1
  · intro h; have h0 := h 0; simp [SinglePauli.hits] at h0

end Papers.arxiv_2103_07510
