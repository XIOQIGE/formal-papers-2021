module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Mironov, "Verification of MPI
   programs", arXiv:2110.08537, https://arxiv.org/abs/2110.08537. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2110_08537.Process

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Set.Insert

/-!
# Matrix Multiplication Signature, Accessors, and `vecmat` (Sections 3 and 5)

This module formalizes the row-matrix multiplication helper `vecmat` from Section 3.2 and the
concrete multi-sorted signature, state accessors, message constructors, patterns, and shared
control-flow edges for the matrix multiplication MPI models of Section 5 in Andrew M. Mironov,
*"Verification of MPI programs"* (`arXiv:2110.08537`).

## Main definitions

- `vecmat`, `vecmatOpt`: row-vector by matrix multiplication and its extension to `Option` rows
  (representing the empty shutdown sentinel `*`).
- `MatMulTy`, `MatMulVal`, `MatMulVar`, `MatMulFunSym`, `matMulSig`: concrete multi-sorted
  signature over an arbitrary semiring `R`.
- `MMState` and state accessors (`rowA`, `matB`, `nRows`, `nWorkersVar`, `rowC`, `iVal`, `jVal`,
  `kVal`, `lVal`, `pVal`, `at0`, `yW`, `jW`, `atW`, `alpha`, `beta`, `gamma`, `chanSenders`,
  `chanTags`).
- Shared variable sets, initial conditions (`managerInitCond`, `auxInitCond`), and receive
  patterns (`patRecvC`, `patRecvW`).

## Main results

- `vecmat_eq_vecMul`: `vecmat v B = v ᵥ* B`.
- `mul_row_eq_vecmat`: `(A * B) i = vecmat (A i) B`.
- `patRecvC_updates_iff`, `patRecvW_updates_iff`: exact update characterizations for `c_0?(C_j,p,j)`
  and `c_r?(Y_r,0,j_r)`.
-/

public section

namespace Papers.arxiv_2110_08537

universe u

section VecMat

variable {R : Type u} [Semiring R]

/-- Row-vector by matrix multiplication corresponding to the C helper `vecmat` in Section 3.2:
for a row `v : Fin L → R` and matrix `B : Matrix (Fin L) (Fin M) R`, entry `j` is
`∑ k, v k * B k j`. -/
def vecmat {L M : ℕ} (v : Fin L → R) (B : Matrix (Fin L) (Fin M) R) : Fin M → R :=
  fun j ↦ ∑ k : Fin L, v k * B k j

/-- `vecmat v B` coincides with Mathlib's row-vector-matrix product `Matrix.vecMul v B`. -/
theorem vecmat_eq_vecMul {L M : ℕ} (v : Fin L → R) (B : Matrix (Fin L) (Fin M) R) :
    vecmat v B = Matrix.vecMul v B := by
  funext j
  simp [vecmat, Matrix.vecMul, dotProduct]

/-- Row `i` of the matrix product `A * B` equals `vecmat (A i) B = Matrix.vecMul (A i) B`
(Section 3.4). -/
theorem mul_row_eq_vecmat {N L M : ℕ} (A : Matrix (Fin N) (Fin L) R)
    (B : Matrix (Fin L) (Fin M) R) (i : Fin N) :
    (A * B) i = vecmat (A i) B := by
  funext j
  simp [Matrix.mul_apply, vecmat]

/-- Extension of `vecmat` to `Option (Fin L → R)` where `none` represents the empty sentinel `*`
used in shutdown messages `c_l!(*, 0, 0)` (Section 5.1). -/
def vecmatOpt {L M : ℕ} (y : Option (Fin L → R)) (B : Matrix (Fin L) (Fin M) R) : Fin M → R :=
  match y with
  | some v => Matrix.vecMul v B
  | none => 0

@[simp]
theorem vecmatOpt_some {L M : ℕ} (v : Fin L → R) (B : Matrix (Fin L) (Fin M) R) :
    vecmatOpt (some v) B = Matrix.vecMul v B := by rfl

end VecMat

/-- Sorts `𝒯` for the matrix multiplication MPI model (Section 5). -/
inductive MatMulTy : Type where
  | bool
  | nat
  | chan
  | rowL
  | rowM
  | matA
  | matB
  | matC
  | natPair
  | msgToW
  | msgToM
  | finset
  | node0
  | nodeW
  deriving DecidableEq

/-- Value domains `𝒟_τ` for `MatMulTy` over a scalar semiring `R : Type u`. -/
abbrev MatMulVal (R : Type u) (L M : ℕ) : MatMulTy → Type u
  | .bool => ULift.{u} Bool
  | .nat => ULift.{u} ℕ
  | .chan => ULift.{u} Channel
  | .rowL => Option (Fin L → R)
  | .rowM => Fin M → R
  | .matA => ℕ → (Fin L → R)
  | .matB => Matrix (Fin L) (Fin M) R
  | .matC => ℕ → (Fin M → R)
  | .natPair => ULift.{u} ℕ × ULift.{u} ℕ
  | .msgToW => Option (Fin L → R) × (ULift.{u} ℕ × ULift.{u} ℕ)
  | .msgToM => (Fin M → R) × (ULift.{u} ℕ × ULift.{u} ℕ)
  | .finset => ULift.{u} (Finset ℕ)
  | .node0 => ULift.{u} (Fin 5)
  | .nodeW => ULift.{u} (Fin 3)

/-- Variables `𝒳` of the matrix multiplication MPI model with `n` worker processes
(Sections 5.1–5.2). -/
inductive MatMulVar (n : ℕ) : MatMulTy → Type where
  /-- Input matrix `A` (rows indexed by `1, ..., N`). -/
  | varA : MatMulVar n .matA
  /-- Input matrix `B`. -/
  | varB : MatMulVar n .matB
  /-- Input row count `N`. -/
  | varN : MatMulVar n .nat
  /-- Input worker count `n = nprocs - 1`. -/
  | varn : MatMulVar n .nat
  /-- Output matrix `C` (private to `P_0`). -/
  | varC : MatMulVar n .matC
  /-- Next unassigned row index `i` (private to `P_0`). -/
  | varI : MatMulVar n .nat
  /-- Last received row index `j` (private to `P_0`). -/
  | varJ : MatMulVar n .nat
  /-- Count `k` of received rows (private to `P_0`). -/
  | varK : MatMulVar n .nat
  /-- Shutdown loop counter `l` (private to `P_0`). -/
  | varL : MatMulVar n .nat
  /-- Last responding worker rank `p` (private to `P_0`). -/
  | varP : MatMulVar n .nat
  /-- Control-flow location `at_{P_0}` of manager `P_0`. -/
  | varAt0 : MatMulVar n .node0
  /-- Row buffer `Y_i` of worker `r` (rank `r.val + 1`). -/
  | varY (r : Fin n) : MatMulVar n .rowL
  /-- Tag buffer `j_i` of worker `r` (rank `r.val + 1`). -/
  | varJW (r : Fin n) : MatMulVar n .nat
  /-- Control-flow location `at_{P_i}` of worker `r`. -/
  | varAtW (r : Fin n) : MatMulVar n .nodeW
  /-- Auxiliary variable `α` (channels `c_1, ..., c_n` with pending work). -/
  | varAlpha : MatMulVar n .finset
  /-- Auxiliary variable `β` (rows currently being computed by workers). -/
  | varBeta : MatMulVar n .finset
  /-- Auxiliary variable `γ` (rows written to `C` by `P_0`). -/
  | varGamma : MatMulVar n .finset
  deriving DecidableEq

/-- Function symbols `ℱ` used in guards, message expressions, and assignments of `𝒫_Π`. -/
inductive MatMulFunSym : Type where
  | chanOf
  | succ
  | minNat
  | leNat
  | ltNat
  | gtNat
  | geNat
  | eqNat
  | neNat
  | andBool
  | isEmptySet
  | insertSet
  | eraseSet
  | rowOfA
  | vecMulRow
  | mkMsgToW
  | mkMsgToM
  deriving DecidableEq

/-- Arity of each function symbol in `MatMulFunSym`. -/
abbrev MatMulFunSym.arity : MatMulFunSym → ℕ
  | .chanOf | .succ | .isEmptySet => 1
  | .minNat | .leNat | .ltNat | .gtNat | .geNat | .eqNat | .neNat
  | .andBool | .insertSet | .eraseSet | .rowOfA | .vecMulRow => 2
  | .mkMsgToW | .mkMsgToM => 3

/-- Argument sorts of each function symbol in `MatMulFunSym`. -/
abbrev MatMulFunSym.argTy : (f : MatMulFunSym) → Fin f.arity → MatMulTy
  | .chanOf, _ => .nat
  | .succ, _ => .nat
  | .isEmptySet, _ => .finset
  | .minNat, _ => .nat
  | .leNat, _ => .nat
  | .ltNat, _ => .nat
  | .gtNat, _ => .nat
  | .geNat, _ => .nat
  | .eqNat, _ => .nat
  | .neNat, _ => .nat
  | .andBool, _ => .bool
  | .insertSet, ⟨0, _⟩ => .finset
  | .insertSet, ⟨1, _⟩ => .nat
  | .eraseSet, ⟨0, _⟩ => .finset
  | .eraseSet, ⟨1, _⟩ => .nat
  | .rowOfA, ⟨0, _⟩ => .matA
  | .rowOfA, ⟨1, _⟩ => .nat
  | .vecMulRow, ⟨0, _⟩ => .rowL
  | .vecMulRow, ⟨1, _⟩ => .matB
  | .mkMsgToW, ⟨0, _⟩ => .rowL
  | .mkMsgToW, ⟨1, _⟩ => .nat
  | .mkMsgToW, ⟨2, _⟩ => .nat
  | .mkMsgToM, ⟨0, _⟩ => .rowM
  | .mkMsgToM, ⟨1, _⟩ => .nat
  | .mkMsgToM, ⟨2, _⟩ => .nat

/-- Result sort of each function symbol in `MatMulFunSym`. -/
abbrev MatMulFunSym.resTy : MatMulFunSym → MatMulTy
  | .chanOf => .chan
  | .succ | .minNat => .nat
  | .leNat | .ltNat | .gtNat | .geNat | .eqNat | .neNat | .andBool | .isEmptySet => .bool
  | .insertSet | .eraseSet => .finset
  | .rowOfA => .rowL
  | .vecMulRow => .rowM
  | .mkMsgToW => .msgToW
  | .mkMsgToM => .msgToM

/-- Semantic interpretation of `MatMulFunSym` over a semiring `R`. -/
@[expose]
def MatMulFunSym.interp (R : Type u) [Semiring R] (L M : ℕ) :
    (f : MatMulFunSym) → ((i : Fin f.arity) → MatMulVal R L M (f.argTy i)) →
      MatMulVal R L M f.resTy
  | .chanOf, args => ⟨Channel.indexed (args ⟨0, by decide⟩).down⟩
  | .succ, args => ⟨(args ⟨0, by decide⟩).down + 1⟩
  | .minNat, args => ⟨min (args ⟨0, by decide⟩).down (args ⟨1, by decide⟩).down⟩
  | .leNat, args => ⟨decide ((args ⟨0, by decide⟩).down ≤ (args ⟨1, by decide⟩).down)⟩
  | .ltNat, args => ⟨decide ((args ⟨0, by decide⟩).down < (args ⟨1, by decide⟩).down)⟩
  | .gtNat, args => ⟨decide ((args ⟨0, by decide⟩).down > (args ⟨1, by decide⟩).down)⟩
  | .geNat, args => ⟨decide ((args ⟨0, by decide⟩).down ≥ (args ⟨1, by decide⟩).down)⟩
  | .eqNat, args => ⟨decide ((args ⟨0, by decide⟩).down = (args ⟨1, by decide⟩).down)⟩
  | .neNat, args => ⟨decide ((args ⟨0, by decide⟩).down ≠ (args ⟨1, by decide⟩).down)⟩
  | .andBool, args => ⟨(args ⟨0, by decide⟩).down && (args ⟨1, by decide⟩).down⟩
  | .isEmptySet, args => ⟨decide ((args ⟨0, by decide⟩).down = ∅)⟩
  | .insertSet, args => ⟨insert (args ⟨1, by decide⟩).down (args ⟨0, by decide⟩).down⟩
  | .eraseSet, args => ⟨(args ⟨0, by decide⟩).down.erase (args ⟨1, by decide⟩).down⟩
  | .rowOfA, args => some ((args ⟨0, by decide⟩) (args ⟨1, by decide⟩).down)
  | .vecMulRow, args => vecmatOpt (args ⟨0, by decide⟩) (args ⟨1, by decide⟩)
  | .mkMsgToW, args => (args ⟨0, by decide⟩, (args ⟨1, by decide⟩, args ⟨2, by decide⟩))
  | .mkMsgToM, args => (args ⟨0, by decide⟩, (args ⟨1, by decide⟩, args ⟨2, by decide⟩))

/-- Concrete `Signature` for the matrix multiplication MPI model. -/
abbrev matMulSig (R : Type u) [Semiring R] (L M n : ℕ) : Signature.{0, u, 0, 0} where
  Ty := MatMulTy
  boolTy := .bool
  natTy := .nat
  chanTy := .chan
  Val := MatMulVal R L M
  valBool := Equiv.ulift
  valNat := Equiv.ulift
  valChan := Equiv.ulift
  Var := MatMulVar n
  FunSym := MatMulFunSym
  arity := MatMulFunSym.arity
  argTy := MatMulFunSym.argTy
  resTy := MatMulFunSym.resTy
  interp := MatMulFunSym.interp R L M

/-- State type of the matrix multiplication distributed process. -/
abbrev MMState (R : Type u) [Semiring R] (L M n : ℕ) : Type u :=
  ProcessState (matMulSig R L M n)

section Accessors

variable {R : Type u} [Semiring R] {L M n : ℕ}

/-- Input matrix `A` (as row lookup `i ↦ A_i`) in state `s`. -/
@[expose] def rowA (s : MMState R L M n) : ℕ → (Fin L → R) := s.val.get .varA

/-- Input matrix `B` in state `s`. -/
@[expose] def matB (s : MMState R L M n) : Matrix (Fin L) (Fin M) R := s.val.get .varB

/-- Input row count `N` in state `s`. -/
@[expose] def nRows (s : MMState R L M n) : ℕ := (s.val.get .varN).down

/-- Input worker count `n` stored in variable `varn` in state `s`. -/
@[expose] def nWorkersVar (s : MMState R L M n) : ℕ := (s.val.get .varn).down

/-- Output matrix `C` (as row lookup `j ↦ C_j`) in state `s`. -/
@[expose] def rowC (s : MMState R L M n) : ℕ → (Fin M → R) := s.val.get .varC

/-- Manager variable `i` in state `s`. -/
@[expose] def iVal (s : MMState R L M n) : ℕ := (s.val.get .varI).down

/-- Manager variable `j` in state `s`. -/
@[expose] def jVal (s : MMState R L M n) : ℕ := (s.val.get .varJ).down

/-- Manager variable `k` in state `s`. -/
@[expose] def kVal (s : MMState R L M n) : ℕ := (s.val.get .varK).down

/-- Manager variable `l` in state `s`. -/
@[expose] def lVal (s : MMState R L M n) : ℕ := (s.val.get .varL).down

/-- Manager variable `p` in state `s`. -/
@[expose] def pVal (s : MMState R L M n) : ℕ := (s.val.get .varP).down

/-- Manager control location `at_{P_0}^s ∈ Fin 5`. -/
@[expose] def at0 (s : MMState R L M n) : Fin 5 := (s.val.get .varAt0).down

/-- Worker `r`'s row buffer `Y_{r+1}^s`. -/
@[expose] def yW (s : MMState R L M n) (r : Fin n) : Option (Fin L → R) := s.val.get (.varY r)

/-- Worker `r`'s tag buffer `j_{r+1}^s`. -/
@[expose] def jW (s : MMState R L M n) (r : Fin n) : ℕ := (s.val.get (.varJW r)).down

/-- Worker `r`'s control location `at_{P_{r+1}}^s ∈ Fin 3`. -/
@[expose] def atW (s : MMState R L M n) (r : Fin n) : Fin 3 := (s.val.get (.varAtW r)).down

/-- Auxiliary variable `α^s`. -/
@[expose] def alpha (s : MMState R L M n) : Finset ℕ := (s.val.get .varAlpha).down

/-- Auxiliary variable `β^s`. -/
@[expose] def beta (s : MMState R L M n) : Finset ℕ := (s.val.get .varBeta).down

/-- Auxiliary variable `γ^s`. -/
@[expose] def gamma (s : MMState R L M n) : Finset ℕ := (s.val.get .varGamma).down

@[simp] theorem rowA_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) : rowA ⟨v, ch⟩ = v.get .varA := rfl
@[simp] theorem rowA_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) : rowA (s.updateChan c q) = rowA s := rfl
@[simp] theorem rowA_updateVal_self (s : MMState R L M n) (v : ℕ → Fin L → R) :
    rowA (s.updateVal .varA v) = v := by simp [rowA, Valuation.update_self]
@[simp] theorem rowA_updateVal_of_ne (s : MMState R L M n) {τ : MatMulTy} {x : MatMulVar n τ}
    (hx : (⟨.matA, .varA⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩) (v : MatMulVal R L M τ) :
    rowA (s.updateVal x v) = rowA s := by simp [rowA, Valuation.update_of_ne, hx]

@[simp] theorem matB_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) : matB ⟨v, ch⟩ = v.get .varB := rfl
@[simp] theorem matB_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) : matB (s.updateChan c q) = matB s := rfl
@[simp] theorem matB_updateVal_self (s : MMState R L M n) (v : Matrix (Fin L) (Fin M) R) :
    matB (s.updateVal .varB v) = v := by simp [matB, Valuation.update_self]
@[simp] theorem matB_updateVal_of_ne (s : MMState R L M n) {τ : MatMulTy} {x : MatMulVar n τ}
    (hx : (⟨.matB, .varB⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩) (v : MatMulVal R L M τ) :
    matB (s.updateVal x v) = matB s := by simp [matB, Valuation.update_of_ne, hx]

@[simp] theorem nRows_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) : nRows ⟨v, ch⟩ = (v.get .varN).down := rfl
@[simp] theorem nRows_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) : nRows (s.updateChan c q) = nRows s := rfl
@[simp] theorem nRows_updateVal_self (s : MMState R L M n) (v : ULift.{u} ℕ) :
    nRows (s.updateVal .varN v) = v.down := by simp [nRows, Valuation.update_self]
@[simp] theorem nRows_updateVal_of_ne (s : MMState R L M n) {τ : MatMulTy} {x : MatMulVar n τ}
    (hx : (⟨.nat, .varN⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩) (v : MatMulVal R L M τ) :
    nRows (s.updateVal x v) = nRows s := by simp [nRows, Valuation.update_of_ne, hx]

@[simp] theorem nWorkersVar_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) :
    nWorkersVar ⟨v, ch⟩ = (v.get .varn).down := rfl
@[simp] theorem nWorkersVar_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) : nWorkersVar (s.updateChan c q) = nWorkersVar s := rfl
@[simp] theorem nWorkersVar_updateVal_self (s : MMState R L M n) (v : ULift.{u} ℕ) :
    nWorkersVar (s.updateVal .varn v) = v.down := by simp [nWorkersVar, Valuation.update_self]
@[simp] theorem nWorkersVar_updateVal_of_ne (s : MMState R L M n) {τ : MatMulTy}
    {x : MatMulVar n τ} (hx : (⟨.nat, .varn⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩)
    (v : MatMulVal R L M τ) :
    nWorkersVar (s.updateVal x v) = nWorkersVar s := by
  simp [nWorkersVar, Valuation.update_of_ne, hx]

@[simp] theorem rowC_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) : rowC ⟨v, ch⟩ = v.get .varC := rfl
@[simp] theorem rowC_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) : rowC (s.updateChan c q) = rowC s := rfl
@[simp] theorem rowC_updateVal_self (s : MMState R L M n) (v : ℕ → Fin M → R) :
    rowC (s.updateVal .varC v) = v := by simp [rowC, Valuation.update_self]
@[simp] theorem rowC_updateVal_of_ne (s : MMState R L M n) {τ : MatMulTy} {x : MatMulVar n τ}
    (hx : (⟨.matC, .varC⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩) (v : MatMulVal R L M τ) :
    rowC (s.updateVal x v) = rowC s := by simp [rowC, Valuation.update_of_ne, hx]

@[simp] theorem iVal_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) : iVal ⟨v, ch⟩ = (v.get .varI).down := rfl
@[simp] theorem iVal_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) : iVal (s.updateChan c q) = iVal s := rfl
@[simp] theorem iVal_updateVal_self (s : MMState R L M n) (v : ULift.{u} ℕ) :
    iVal (s.updateVal .varI v) = v.down := by simp [iVal, Valuation.update_self]
@[simp] theorem iVal_updateVal_of_ne (s : MMState R L M n) {τ : MatMulTy} {x : MatMulVar n τ}
    (hx : (⟨.nat, .varI⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩) (v : MatMulVal R L M τ) :
    iVal (s.updateVal x v) = iVal s := by simp [iVal, Valuation.update_of_ne, hx]

@[simp] theorem jVal_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) : jVal ⟨v, ch⟩ = (v.get .varJ).down := rfl
@[simp] theorem jVal_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) : jVal (s.updateChan c q) = jVal s := rfl
@[simp] theorem jVal_updateVal_self (s : MMState R L M n) (v : ULift.{u} ℕ) :
    jVal (s.updateVal .varJ v) = v.down := by simp [jVal, Valuation.update_self]
@[simp] theorem jVal_updateVal_of_ne (s : MMState R L M n) {τ : MatMulTy} {x : MatMulVar n τ}
    (hx : (⟨.nat, .varJ⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩) (v : MatMulVal R L M τ) :
    jVal (s.updateVal x v) = jVal s := by simp [jVal, Valuation.update_of_ne, hx]

@[simp] theorem kVal_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) : kVal ⟨v, ch⟩ = (v.get .varK).down := rfl
@[simp] theorem kVal_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) : kVal (s.updateChan c q) = kVal s := rfl
@[simp] theorem kVal_updateVal_self (s : MMState R L M n) (v : ULift.{u} ℕ) :
    kVal (s.updateVal .varK v) = v.down := by simp [kVal, Valuation.update_self]
@[simp] theorem kVal_updateVal_of_ne (s : MMState R L M n) {τ : MatMulTy} {x : MatMulVar n τ}
    (hx : (⟨.nat, .varK⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩) (v : MatMulVal R L M τ) :
    kVal (s.updateVal x v) = kVal s := by simp [kVal, Valuation.update_of_ne, hx]

@[simp] theorem lVal_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) : lVal ⟨v, ch⟩ = (v.get .varL).down := rfl
@[simp] theorem lVal_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) : lVal (s.updateChan c q) = lVal s := rfl
@[simp] theorem lVal_updateVal_self (s : MMState R L M n) (v : ULift.{u} ℕ) :
    lVal (s.updateVal .varL v) = v.down := by simp [lVal, Valuation.update_self]
@[simp] theorem lVal_updateVal_of_ne (s : MMState R L M n) {τ : MatMulTy} {x : MatMulVar n τ}
    (hx : (⟨.nat, .varL⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩) (v : MatMulVal R L M τ) :
    lVal (s.updateVal x v) = lVal s := by simp [lVal, Valuation.update_of_ne, hx]

@[simp] theorem pVal_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) : pVal ⟨v, ch⟩ = (v.get .varP).down := rfl
@[simp] theorem pVal_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) : pVal (s.updateChan c q) = pVal s := rfl
@[simp] theorem pVal_updateVal_self (s : MMState R L M n) (v : ULift.{u} ℕ) :
    pVal (s.updateVal .varP v) = v.down := by simp [pVal, Valuation.update_self]
@[simp] theorem pVal_updateVal_of_ne (s : MMState R L M n) {τ : MatMulTy} {x : MatMulVar n τ}
    (hx : (⟨.nat, .varP⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩) (v : MatMulVal R L M τ) :
    pVal (s.updateVal x v) = pVal s := by simp [pVal, Valuation.update_of_ne, hx]

@[simp] theorem at0_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) : at0 ⟨v, ch⟩ = (v.get .varAt0).down := rfl
@[simp] theorem at0_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) : at0 (s.updateChan c q) = at0 s := rfl
@[simp] theorem at0_updateVal_self (s : MMState R L M n) (v : ULift.{u} (Fin 5)) :
    at0 (s.updateVal .varAt0 v) = v.down := by simp [at0, Valuation.update_self]
@[simp] theorem at0_updateVal_of_ne (s : MMState R L M n) {τ : MatMulTy} {x : MatMulVar n τ}
    (hx : (⟨.node0, .varAt0⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩) (v : MatMulVal R L M τ) :
    at0 (s.updateVal x v) = at0 s := by simp [at0, Valuation.update_of_ne, hx]

@[simp] theorem yW_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) (r : Fin n) :
    yW ⟨v, ch⟩ r = v.get (.varY r) := rfl
@[simp] theorem yW_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) (r : Fin n) : yW (s.updateChan c q) r = yW s r := rfl
@[simp] theorem yW_updateVal_self (s : MMState R L M n) (r : Fin n) (v : Option (Fin L → R)) :
    yW (s.updateVal (.varY r) v) r = v := by simp [yW, Valuation.update_self]
@[simp] theorem yW_updateVal_of_ne (s : MMState R L M n) (r : Fin n) {τ : MatMulTy}
    {x : MatMulVar n τ} (hx : (⟨.rowL, .varY r⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩)
    (v : MatMulVal R L M τ) :
    yW (s.updateVal x v) r = yW s r := by simp [yW, Valuation.update_of_ne, hx]

@[simp] theorem jW_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) (r : Fin n) :
    jW ⟨v, ch⟩ r = (v.get (.varJW r)).down := rfl
@[simp] theorem jW_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) (r : Fin n) : jW (s.updateChan c q) r = jW s r := rfl
@[simp] theorem jW_updateVal_self (s : MMState R L M n) (r : Fin n) (v : ULift.{u} ℕ) :
    jW (s.updateVal (.varJW r) v) r = v.down := by simp [jW, Valuation.update_self]
@[simp] theorem jW_updateVal_of_ne (s : MMState R L M n) (r : Fin n) {τ : MatMulTy}
    {x : MatMulVar n τ} (hx : (⟨.nat, .varJW r⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩)
    (v : MatMulVal R L M τ) :
    jW (s.updateVal x v) r = jW s r := by simp [jW, Valuation.update_of_ne, hx]

@[simp] theorem atW_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) (r : Fin n) :
    atW ⟨v, ch⟩ r = (v.get (.varAtW r)).down := rfl
@[simp] theorem atW_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) (r : Fin n) : atW (s.updateChan c q) r = atW s r := rfl
@[simp] theorem atW_updateVal_self (s : MMState R L M n) (r : Fin n) (v : ULift.{u} (Fin 3)) :
    atW (s.updateVal (.varAtW r) v) r = v.down := by simp [atW, Valuation.update_self]
@[simp] theorem atW_updateVal_of_ne (s : MMState R L M n) (r : Fin n) {τ : MatMulTy}
    {x : MatMulVar n τ} (hx : (⟨.nodeW, .varAtW r⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩)
    (v : MatMulVal R L M τ) :
    atW (s.updateVal x v) r = atW s r := by simp [atW, Valuation.update_of_ne, hx]

@[simp] theorem alpha_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) : alpha ⟨v, ch⟩ = (v.get .varAlpha).down := rfl
@[simp] theorem alpha_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) : alpha (s.updateChan c q) = alpha s := rfl
@[simp] theorem alpha_updateVal_self (s : MMState R L M n) (v : ULift.{u} (Finset ℕ)) :
    alpha (s.updateVal .varAlpha v) = v.down := by simp [alpha, Valuation.update_self]
@[simp] theorem alpha_updateVal_of_ne (s : MMState R L M n) {τ : MatMulTy} {x : MatMulVar n τ}
    (hx : (⟨.finset, .varAlpha⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩)
    (v : MatMulVal R L M τ) :
    alpha (s.updateVal x v) = alpha s := by simp [alpha, Valuation.update_of_ne, hx]

@[simp] theorem beta_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) : beta ⟨v, ch⟩ = (v.get .varBeta).down := rfl
@[simp] theorem beta_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) : beta (s.updateChan c q) = beta s := rfl
@[simp] theorem beta_updateVal_self (s : MMState R L M n) (v : ULift.{u} (Finset ℕ)) :
    beta (s.updateVal .varBeta v) = v.down := by simp [beta, Valuation.update_self]
@[simp] theorem beta_updateVal_of_ne (s : MMState R L M n) {τ : MatMulTy} {x : MatMulVar n τ}
    (hx : (⟨.finset, .varBeta⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩)
    (v : MatMulVal R L M τ) :
    beta (s.updateVal x v) = beta s := by simp [beta, Valuation.update_of_ne, hx]

@[simp] theorem gamma_mk (v : Valuation (matMulSig R L M n))
    (ch : Channel → Queue (matMulSig R L M n)) : gamma ⟨v, ch⟩ = (v.get .varGamma).down := rfl
@[simp] theorem gamma_updateChan (s : MMState R L M n) (c : Channel)
    (q : Queue (matMulSig R L M n)) : gamma (s.updateChan c q) = gamma s := rfl
@[simp] theorem gamma_updateVal_self (s : MMState R L M n) (v : ULift.{u} (Finset ℕ)) :
    gamma (s.updateVal .varGamma v) = v.down := by simp [gamma, Valuation.update_self]
@[simp] theorem gamma_updateVal_of_ne (s : MMState R L M n) {τ : MatMulTy} {x : MatMulVar n τ}
    (hx : (⟨.finset, .varGamma⟩ : TypedVar (matMulSig R L M n)) ≠ ⟨τ, x⟩)
    (v : MatMulVal R L M τ) :
    gamma (s.updateVal x v) = gamma s := by simp [gamma, Valuation.update_of_ne, hx]

/-- Dynamic value constructor for worker-bound messages `(y, src, tag)` on channel `c_r`. -/
@[expose] def mkWorkerMsg (y : Option (Fin L → R)) (src tag : ℕ) : DynVal (matMulSig R L M n) :=
  ⟨.msgToW, (y, (⟨src⟩, ⟨tag⟩))⟩

/-- Dynamic value constructor for manager-bound messages `(row, src, tag)` on channel `c_0`. -/
@[expose] def mkManagerMsg (row : Fin M → R) (src tag : ℕ) : DynVal (matMulSig R L M n) :=
  ⟨.msgToM, (row, (⟨src⟩, ⟨tag⟩))⟩

/-- Extract the 2nd component (sender rank) of a dynamically typed message if it is a manager
or worker triple. -/
def dynMsgSender : DynVal (matMulSig R L M n) → Option ℕ
  | ⟨.msgToM, (_, (⟨r⟩, _))⟩ => some r
  | ⟨.msgToW, (_, (⟨r⟩, _))⟩ => some r
  | _ => none

/-- Extract the 3rd component (row tag) of a dynamically typed message if it is a manager
or worker triple. -/
def dynMsgTag : DynVal (matMulSig R L M n) → Option ℕ
  | ⟨.msgToM, (_, (_, ⟨t⟩))⟩ => some t
  | ⟨.msgToW, (_, (_, ⟨t⟩))⟩ => some t
  | _ => none

@[simp]
theorem dynMsgSender_mkManagerMsg (row : Fin M → R) (src tag : ℕ) :
    dynMsgSender (mkManagerMsg (R := R) (L := L) (M := M) (n := n) row src tag) = some src := by
  rfl

@[simp]
theorem dynMsgSender_mkWorkerMsg (y : Option (Fin L → R)) (src tag : ℕ) :
    dynMsgSender (mkWorkerMsg (R := R) (L := L) (M := M) (n := n) y src tag) = some src := by
  rfl

@[simp]
theorem dynMsgTag_mkManagerMsg (row : Fin M → R) (src tag : ℕ) :
    dynMsgTag (mkManagerMsg (R := R) (L := L) (M := M) (n := n) row src tag) = some tag := by
  rfl

@[simp]
theorem dynMsgTag_mkWorkerMsg (y : Option (Fin L → R)) (src tag : ℕ) :
    dynMsgTag (mkWorkerMsg (R := R) (L := L) (M := M) (n := n) y src tag) = some tag := by
  rfl

/-- Injectivity of `mkWorkerMsg` on payload, sender, and tag. -/
theorem mkWorkerMsg_inj {y₁ y₂ : Option (Fin L → R)} {s₁ s₂ t₁ t₂ : ℕ}
    (h : mkWorkerMsg (R := R) (L := L) (M := M) (n := n) y₁ s₁ t₁ =
      mkWorkerMsg (R := R) (L := L) (M := M) (n := n) y₂ s₂ t₂) :
    y₁ = y₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  unfold mkWorkerMsg at h
  have h' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact ⟨congrArg Prod.fst h', congrArg (fun x ↦ x.2.1.down) h',
    congrArg (fun x ↦ x.2.2.down) h'⟩

/-- Injectivity of `mkManagerMsg` on row, sender, and tag. -/
theorem mkManagerMsg_inj {r₁ r₂ : Fin M → R} {s₁ s₂ t₁ t₂ : ℕ}
    (h : mkManagerMsg (R := R) (L := L) (M := M) (n := n) r₁ s₁ t₁ =
      mkManagerMsg (R := R) (L := L) (M := M) (n := n) r₂ s₂ t₂) :
    r₁ = r₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  unfold mkManagerMsg at h
  have h' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact ⟨congrArg Prod.fst h', congrArg (fun x ↦ x.2.1.down) h',
    congrArg (fun x ↦ x.2.2.down) h'⟩

/-- The set `[c]^s_2` of 2nd components (senders) of triples currently in channel `c`. -/
def chanSenders (s : MMState R L M n) (c : Channel) : Finset ℕ :=
  ((s.chan c).filterMap dynMsgSender).toFinset

/-- The set `[c]^s_3` of 3rd components (tags) of triples currently in channel `c`. -/
def chanTags (s : MMState R L M n) (c : Channel) : Finset ℕ :=
  ((s.chan c).filterMap dynMsgTag).toFinset

theorem mem_chanSenders_iff (s : MMState R L M n) (c : Channel) (x : ℕ) :
    x ∈ chanSenders s c ↔ ∃ m ∈ s.chan c, dynMsgSender m = some x := by
  simp [chanSenders]

theorem mem_chanTags_iff (s : MMState R L M n) (c : Channel) (x : ℕ) :
    x ∈ chanTags s c ↔ ∃ m ∈ s.chan c, dynMsgTag m = some x := by
  simp [chanTags]

end Accessors

section TermHelpers

variable (R : Type u) [Semiring R] (L M n : ℕ)

/-- Shorthand for terms over `matMulSig R L M n`. -/
abbrev MMTerm (τ : MatMulTy) := Term (matMulSig R L M n) τ

/-- Apply a unary function symbol in `MatMulFunSym`. -/
def mmApp1 (f : MatMulFunSym) (hf : f.arity = 1) (e : MMTerm R L M n (f.argTy ⟨0, by omega⟩)) :
    MMTerm R L M n f.resTy :=
  Term.app (sig := matMulSig R L M n) f fun (i : Fin f.arity) ↦
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
    hi ▸ e

/-- Apply a binary function symbol in `MatMulFunSym`. -/
def mmApp2 (f : MatMulFunSym) (hf : f.arity = 2)
    (e₁ : MMTerm R L M n (f.argTy ⟨0, by omega⟩))
    (e₂ : MMTerm R L M n (f.argTy ⟨1, by omega⟩)) :
    MMTerm R L M n f.resTy :=
  Term.app (sig := matMulSig R L M n) f fun (i : Fin f.arity) ↦
    if h0 : i.val = 0 then
      (Fin.ext h0 : i = ⟨0, by omega⟩) ▸ e₁
    else
      have h1 : i.val = 1 := by have := i.isLt; omega
      (Fin.ext h1 : i = ⟨1, by omega⟩) ▸ e₂

/-- Apply a ternary function symbol in `MatMulFunSym`. -/
def mmApp3 (f : MatMulFunSym) (hf : f.arity = 3)
    (e₁ : MMTerm R L M n (f.argTy ⟨0, by omega⟩))
    (e₂ : MMTerm R L M n (f.argTy ⟨1, by omega⟩))
    (e₃ : MMTerm R L M n (f.argTy ⟨2, by omega⟩)) :
    MMTerm R L M n f.resTy :=
  Term.app (sig := matMulSig R L M n) f fun (i : Fin f.arity) ↦
    if h0 : i.val = 0 then
      (Fin.ext h0 : i = ⟨0, by omega⟩) ▸ e₁
    else if h1 : i.val = 1 then
      (Fin.ext h1 : i = ⟨1, by omega⟩) ▸ e₂
    else
      have h2 : i.val = 2 := by have := i.isLt; omega
      (Fin.ext h2 : i = ⟨2, by omega⟩) ▸ e₃

/-- Natural-number literal term. -/
def mmNat (k : ℕ) : MMTerm R L M n .nat := .val ⟨k⟩
/-- Channel term `c_e`. -/
def mmChan (e : MMTerm R L M n .nat) : MMTerm R L M n .chan := mmApp1 R L M n .chanOf rfl e
/-- Successor term `e + 1`. -/
def mmSucc (e : MMTerm R L M n .nat) : MMTerm R L M n .nat := mmApp1 R L M n .succ rfl e
/-- Minimum term `min(a, b)`. -/
def mmMin (a b : MMTerm R L M n .nat) : MMTerm R L M n .nat := mmApp2 R L M n .minNat rfl a b
/-- Comparison formula `a ≤ b`. -/
def mmLe (a b : MMTerm R L M n .nat) : MMTerm R L M n .bool := mmApp2 R L M n .leNat rfl a b
/-- Comparison formula `a < b`. -/
def mmLt (a b : MMTerm R L M n .nat) : MMTerm R L M n .bool := mmApp2 R L M n .ltNat rfl a b
/-- Comparison formula `a > b`. -/
def mmGt (a b : MMTerm R L M n .nat) : MMTerm R L M n .bool := mmApp2 R L M n .gtNat rfl a b
/-- Comparison formula `a ≥ b`. -/
def mmGe (a b : MMTerm R L M n .nat) : MMTerm R L M n .bool := mmApp2 R L M n .geNat rfl a b
/-- Equality formula `a = b`. -/
def mmEq (a b : MMTerm R L M n .nat) : MMTerm R L M n .bool := mmApp2 R L M n .eqNat rfl a b
/-- Disequality formula `a ≠ b`. -/
def mmNe (a b : MMTerm R L M n .nat) : MMTerm R L M n .bool := mmApp2 R L M n .neNat rfl a b
/-- Conjunction formula `a ∧ b`. -/
def mmAnd (a b : MMTerm R L M n .bool) : MMTerm R L M n .bool := mmApp2 R L M n .andBool rfl a b
/-- Emptiness formula `s = ∅`. -/
def mmIsEmpty (s : MMTerm R L M n .finset) : MMTerm R L M n .bool :=
  mmApp1 R L M n .isEmptySet rfl s
/-- Insertion term `s ∪ {e}`. -/
def mmInsert (s : MMTerm R L M n .finset) (e : MMTerm R L M n .nat) : MMTerm R L M n .finset :=
  mmApp2 R L M n .insertSet rfl s e
/-- Deletion term `s \ {e}`. -/
def mmErase (s : MMTerm R L M n .finset) (e : MMTerm R L M n .nat) : MMTerm R L M n .finset :=
  mmApp2 R L M n .eraseSet rfl s e
/-- Row-lookup term `A_e`. -/
def mmRowA (e : MMTerm R L M n .nat) : MMTerm R L M n .rowL :=
  mmApp2 R L M n .rowOfA rfl (.var .varA) e
/-- Row-matrix product term `y B`. -/
def mmVecMul (y : MMTerm R L M n .rowL) : MMTerm R L M n .rowM :=
  mmApp2 R L M n .vecMulRow rfl y (.var .varB)
/-- Worker-bound message triple `(y, s, t)`. -/
def mmMsgW (y : MMTerm R L M n .rowL) (s t : MMTerm R L M n .nat) : MMTerm R L M n .msgToW :=
  mmApp3 R L M n .mkMsgToW rfl y s t
/-- Manager-bound message triple `(row, s, t)`. -/
def mmMsgM (row : MMTerm R L M n .rowM) (s t : MMTerm R L M n .nat) : MMTerm R L M n .msgToM :=
  mmApp3 R L M n .mkMsgToM rfl row s t

private def matCArrayEquiv :
    (ℕ → Fin M → R) ≃ (ULift.{u} ℕ → Fin M → R) where
  toFun f k := f k.down
  invFun g k := g ⟨k⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Receive pattern `(C_j, p, j)` on manager channel `c_0`. -/
def patRecvC : Pattern (matMulSig R L M n) .msgToM :=
  Pattern.pair (sig := matMulSig R L M n) (τ₁ := .rowM) (τ₂ := .natPair) (τ := .msgToM)
    (Equiv.refl _)
    (Pattern.arrayElem (sig := matMulSig R L M n) (κ := .nat) (ν := .rowM) (τArr := .matC)
      (matCArrayEquiv R M) .varC (.var .varJ))
    (Pattern.pair (sig := matMulSig R L M n) (τ₁ := .nat) (τ₂ := .nat) (τ := .natPair)
      (Equiv.refl _) (.var .varP) (.var .varJ))

/-- Receive pattern `(Y_r, 0, j_r)` on worker channel `c_{r+1}`. -/
def patRecvW (r : Fin n) : Pattern (matMulSig R L M n) .msgToW :=
  Pattern.pair (sig := matMulSig R L M n) (τ₁ := .rowL) (τ₂ := .natPair) (τ := .msgToW)
    (Equiv.refl _)
    (.var (.varY r))
    (Pattern.pair (sig := matMulSig R L M n) (τ₁ := .nat) (τ₂ := .nat) (τ := .natPair)
      (Equiv.refl _) (Pattern.const (sig := matMulSig R L M n) (τ := .nat) ⟨0⟩) (.var (.varJW r)))

/-- Initial condition `φ_{P_0} = (N ≥ 1) ∧ (i = 1) ∧ (k = 0) ∧ (l = 1)` (Section 5.1, line 953),
together with `nVar = n` tying the MPI communicator size variable `n = nprocs - 1` to the number
`n` of worker processes. -/
def managerInitCond : Formula (matMulSig R L M n) :=
  mmAnd R L M n
    (mmAnd R L M n (mmGe R L M n (.var .varN) (mmNat R L M n 1))
      (mmEq R L M n (.var .varI) (mmNat R L M n 1)))
    (mmAnd R L M n
      (mmAnd R L M n (mmEq R L M n (.var .varK) (mmNat R L M n 0))
        (mmEq R L M n (.var .varL) (mmNat R L M n 1)))
      (mmEq R L M n (.var .varn) (mmNat R L M n n)))

/-- Auxiliary initial condition `(α = ∅) ∧ (β = ∅) ∧ (γ = ∅)` (Section 5.2, line 1126). -/
def auxInitCond : Formula (matMulSig R L M n) :=
  mmAnd R L M n
    (mmIsEmpty R L M n (.var .varAlpha))
    (mmAnd R L M n (mmIsEmpty R L M n (.var .varBeta)) (mmIsEmpty R L M n (.var .varGamma)))

/-- Input variables `X_{P_0} = {A, B, N, n}` of manager `P_0`. -/
def managerInputVars : Set (TypedVar (matMulSig R L M n)) :=
  {⟨.matA, .varA⟩, ⟨.matB, .varB⟩, ⟨.nat, .varN⟩, ⟨.nat, .varn⟩}

/-- Private variables `X̂_{P_0} = {C, i, j, k, l, p, at_{P_0}}` of manager `P_0`. -/
def managerPrivVars : Set (TypedVar (matMulSig R L M n)) :=
  {⟨.matC, .varC⟩, ⟨.nat, .varI⟩, ⟨.nat, .varJ⟩, ⟨.nat, .varK⟩,
   ⟨.nat, .varL⟩, ⟨.nat, .varP⟩, ⟨.node0, .varAt0⟩}

/-- Input variables `X_{P_r} = {B}` of worker `r`. -/
def workerInputVars : Set (TypedVar (matMulSig R L M n)) :=
  {⟨.matB, .varB⟩}

/-- Private variables `X̂_{P_r} = {Y_r, j_r, at_{P_r}}` of worker `r`. -/
def workerPrivVars (r : Fin n) : Set (TypedVar (matMulSig R L M n)) :=
  {⟨.rowL, .varY r⟩, ⟨.nat, .varJW r⟩, ⟨.nodeW, .varAtW r⟩}

/-- Auxiliary (ghost) variables `ℐ = {α, β, γ}` of the augmented model (Section 5.2). -/
def matMulAuxVars : Set (TypedVar (matMulSig R L M n)) :=
  {⟨.finset, .varAlpha⟩, ⟨.finset, .varBeta⟩, ⟨.finset, .varGamma⟩}

theorem mem_managerPrivVars_iff (x : TypedVar (matMulSig R L M n)) :
    x ∈ managerPrivVars R L M n ↔
      x = ⟨.matC, .varC⟩ ∨ x = ⟨.nat, .varI⟩ ∨ x = ⟨.nat, .varJ⟩ ∨ x = ⟨.nat, .varK⟩ ∨
      x = ⟨.nat, .varL⟩ ∨ x = ⟨.nat, .varP⟩ ∨ x = ⟨.node0, .varAt0⟩ := by
  simp [managerPrivVars]

theorem mem_workerPrivVars_iff (r : Fin n) (x : TypedVar (matMulSig R L M n)) :
    x ∈ workerPrivVars R L M n r ↔
      x = ⟨.rowL, .varY r⟩ ∨ x = ⟨.nat, .varJW r⟩ ∨ x = ⟨.nodeW, .varAtW r⟩ := by
  simp [workerPrivVars]

theorem mem_matMulAuxVars_iff (x : TypedVar (matMulSig R L M n)) :
    x ∈ matMulAuxVars R L M n ↔
      x = ⟨.finset, .varAlpha⟩ ∨ x = ⟨.finset, .varBeta⟩ ∨ x = ⟨.finset, .varGamma⟩ := by
  simp [matMulAuxVars]

/-- Disjointness of manager input and private variables. -/
theorem disjoint_managerInput_managerPriv :
    Disjoint (managerInputVars R L M n) (managerPrivVars R L M n) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [managerInputVars, managerPrivVars, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx1 hx2
  rcases hx1 with rfl | rfl | rfl | rfl <;>
    rcases hx2 with h | h | h | h | h | h | h <;> cases h

/-- Disjointness of worker input and private variables. -/
theorem disjoint_workerInput_workerPriv (r : Fin n) :
    Disjoint (workerInputVars R L M n) (workerPrivVars R L M n r) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [workerInputVars, workerPrivVars, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
  subst hx1
  rcases hx2 with h | h | h <;> cases h

/-- Disjointness of manager private and worker private variables. -/
theorem disjoint_managerPriv_workerPriv (r : Fin n) :
    Disjoint (managerPrivVars R L M n) (workerPrivVars R L M n r) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [managerPrivVars, workerPrivVars, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
  rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hx2 with h | h | h <;> cases h

/-- Pairwise disjointness of distinct workers' private variables. -/
theorem disjoint_workerPriv_workerPriv {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) :
    Disjoint (workerPrivVars R L M n r₁) (workerPrivVars R L M n r₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [workerPrivVars, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
  rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h <;>
    cases h <;> exact hne rfl

/-- Disjointness of manager input and worker private variables. -/
theorem disjoint_managerInput_workerPriv (r : Fin n) :
    Disjoint (managerInputVars R L M n) (workerPrivVars R L M n r) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [managerInputVars, workerPrivVars, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
  rcases hx1 with rfl | rfl | rfl | rfl <;> rcases hx2 with h | h | h <;> cases h

/-- Disjointness of worker input and manager private variables. -/
theorem disjoint_workerInput_managerPriv :
    Disjoint (workerInputVars R L M n) (managerPrivVars R L M n) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [workerInputVars, managerPrivVars, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
  subst hx1
  rcases hx2 with h | h | h | h | h | h | h <;> cases h

/-- Disjointness of manager input and auxiliary variables. -/
theorem disjoint_managerInput_aux :
    Disjoint (managerInputVars R L M n) (matMulAuxVars R L M n) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [managerInputVars, matMulAuxVars, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
  rcases hx1 with rfl | rfl | rfl | rfl <;> rcases hx2 with h | h | h <;> cases h

/-- Disjointness of worker input and auxiliary variables. -/
theorem disjoint_workerInput_aux :
    Disjoint (workerInputVars R L M n) (matMulAuxVars R L M n) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [workerInputVars, matMulAuxVars, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
  subst hx1
  rcases hx2 with h | h | h <;> cases h

/-- Disjointness of manager private and auxiliary variables. -/
theorem disjoint_managerPriv_aux :
    Disjoint (managerPrivVars R L M n) (matMulAuxVars R L M n) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [managerPrivVars, matMulAuxVars, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
  rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hx2 with h | h | h <;> cases h

/-- Disjointness of worker private and auxiliary variables. -/
theorem disjoint_workerPriv_aux (r : Fin n) :
    Disjoint (workerPrivVars R L M n r) (matMulAuxVars R L M n) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [workerPrivVars, matMulAuxVars, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
  rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h <;> cases h

end TermHelpers

section TermEvalLemmas

variable {R : Type u} [Semiring R] {L M n : ℕ}

@[simp]
theorem eval_mmNat (ρ : Valuation (matMulSig R L M n)) (k : ℕ) :
    (mmNat R L M n k).eval ρ = ⟨k⟩ := by
  simp [mmNat]

theorem evalChan_mmChan (ρ : Valuation (matMulSig R L M n)) (e : MMTerm R L M n .nat) :
    (mmChan R L M n e).evalChan ρ = .indexed (e.eval ρ).down := by
  rw [Term.evalChan_eq]
  unfold mmChan mmApp1
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

@[simp]
theorem eval_mmSucc (ρ : Valuation (matMulSig R L M n)) (e : MMTerm R L M n .nat) :
    (mmSucc R L M n e).eval ρ = ⟨(e.eval ρ).down + 1⟩ := by
  unfold mmSucc mmApp1
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

@[simp]
theorem eval_mmMin (ρ : Valuation (matMulSig R L M n)) (a b : MMTerm R L M n .nat) :
    (mmMin R L M n a b).eval ρ = ⟨min (a.eval ρ).down (b.eval ρ).down⟩ := by
  unfold mmMin mmApp2
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

theorem evalBool_mmLe (ρ : Valuation (matMulSig R L M n)) (a b : MMTerm R L M n .nat) :
    (mmLe R L M n a b).evalBool ρ = decide ((a.eval ρ).down ≤ (b.eval ρ).down) := by
  rw [Term.evalBool_eq]
  unfold mmLe mmApp2
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

theorem evalBool_mmLt (ρ : Valuation (matMulSig R L M n)) (a b : MMTerm R L M n .nat) :
    (mmLt R L M n a b).evalBool ρ = decide ((a.eval ρ).down < (b.eval ρ).down) := by
  rw [Term.evalBool_eq]
  unfold mmLt mmApp2
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

theorem evalBool_mmGt (ρ : Valuation (matMulSig R L M n)) (a b : MMTerm R L M n .nat) :
    (mmGt R L M n a b).evalBool ρ = decide ((a.eval ρ).down > (b.eval ρ).down) := by
  rw [Term.evalBool_eq]
  unfold mmGt mmApp2
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

theorem evalBool_mmGe (ρ : Valuation (matMulSig R L M n)) (a b : MMTerm R L M n .nat) :
    (mmGe R L M n a b).evalBool ρ = decide ((a.eval ρ).down ≥ (b.eval ρ).down) := by
  rw [Term.evalBool_eq]
  unfold mmGe mmApp2
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

theorem evalBool_mmEq (ρ : Valuation (matMulSig R L M n)) (a b : MMTerm R L M n .nat) :
    (mmEq R L M n a b).evalBool ρ = decide ((a.eval ρ).down = (b.eval ρ).down) := by
  rw [Term.evalBool_eq]
  unfold mmEq mmApp2
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

theorem evalBool_mmNe (ρ : Valuation (matMulSig R L M n)) (a b : MMTerm R L M n .nat) :
    (mmNe R L M n a b).evalBool ρ = decide ((a.eval ρ).down ≠ (b.eval ρ).down) := by
  rw [Term.evalBool_eq]
  unfold mmNe mmApp2
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

theorem evalBool_mmAnd (ρ : Valuation (matMulSig R L M n)) (a b : MMTerm R L M n .bool) :
    (mmAnd R L M n a b).evalBool ρ = (a.evalBool ρ && b.evalBool ρ) := by
  rw [Term.evalBool_eq]
  unfold mmAnd mmApp2
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

theorem evalBool_mmIsEmpty (ρ : Valuation (matMulSig R L M n)) (s : MMTerm R L M n .finset) :
    (mmIsEmpty R L M n s).evalBool ρ = decide ((s.eval ρ).down = ∅) := by
  rw [Term.evalBool_eq]
  unfold mmIsEmpty mmApp1
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

@[simp]
theorem eval_mmInsert (ρ : Valuation (matMulSig R L M n)) (s : MMTerm R L M n .finset)
    (e : MMTerm R L M n .nat) :
    (mmInsert R L M n s e).eval ρ = ⟨insert (e.eval ρ).down (s.eval ρ).down⟩ := by
  unfold mmInsert mmApp2
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

@[simp]
theorem eval_mmErase (ρ : Valuation (matMulSig R L M n)) (s : MMTerm R L M n .finset)
    (e : MMTerm R L M n .nat) :
    (mmErase R L M n s e).eval ρ = ⟨(s.eval ρ).down.erase (e.eval ρ).down⟩ := by
  unfold mmErase mmApp2
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

@[simp]
theorem eval_mmRowA (ρ : Valuation (matMulSig R L M n)) (e : MMTerm R L M n .nat) :
    (mmRowA R L M n e).eval ρ = some (ρ.get .varA (e.eval ρ).down) := by
  unfold mmRowA mmApp2
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

@[simp]
theorem eval_mmVecMul (ρ : Valuation (matMulSig R L M n)) (y : MMTerm R L M n .rowL) :
    (mmVecMul R L M n y).eval ρ = vecmatOpt (y.eval ρ) (ρ.get .varB) := by
  unfold mmVecMul mmApp2
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

@[simp]
theorem eval_mmMsgW (ρ : Valuation (matMulSig R L M n))
    (y : MMTerm R L M n .rowL) (s t : MMTerm R L M n .nat) :
    (mmMsgW R L M n y s t).eval ρ = (y.eval ρ, (s.eval ρ, t.eval ρ)) := by
  unfold mmMsgW mmApp3
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

@[simp]
theorem eval_mmMsgM (ρ : Valuation (matMulSig R L M n))
    (row : MMTerm R L M n .rowM) (s t : MMTerm R L M n .nat) :
    (mmMsgM R L M n row s t).eval ρ = (row.eval ρ, (s.eval ρ, t.eval ρ)) := by
  unfold mmMsgM mmApp3
  rw [Term.eval_app]
  simp [MatMulFunSym.interp]

/-- Evaluation characterization of `managerInitCond`. -/
theorem evalBool_managerInitCond_iff (ρ : Valuation (matMulSig R L M n)) :
    (managerInitCond R L M n).evalBool ρ = true ↔
      1 ≤ (ρ.get .varN).down ∧ (ρ.get .varI).down = 1 ∧ (ρ.get .varK).down = 0 ∧
      (ρ.get .varL).down = 1 ∧ (ρ.get .varn).down = n := by
  simp only [managerInitCond, evalBool_mmAnd, evalBool_mmGe, evalBool_mmEq, eval_mmNat,
    Term.eval_var, Bool.and_eq_true, decide_eq_true_eq]
  tauto

/-- Evaluation characterization of `auxInitCond`. -/
theorem evalBool_auxInitCond_iff (ρ : Valuation (matMulSig R L M n)) :
    (auxInitCond R L M n).evalBool ρ = true ↔
      (ρ.get .varAlpha).down = ∅ ∧ (ρ.get .varBeta).down = ∅ ∧ (ρ.get .varGamma).down = ∅ := by
  simp only [auxInitCond, evalBool_mmAnd, evalBool_mmIsEmpty, Term.eval_var, Bool.and_eq_true,
    decide_eq_true_eq]

/-- Exact characterization of `Pattern.Updates` for the manager receive pattern `(C_j, p, j)`. -/
theorem patRecvC_updates_iff {mutVars : Set (TypedVar (matMulSig R L M n))}
    (hC : ⟨.matC, .varC⟩ ∈ mutVars) (hP : ⟨.nat, .varP⟩ ∈ mutVars) (hJ : ⟨.nat, .varJ⟩ ∈ mutVars)
    (ρ ρ' : Valuation (matMulSig R L M n)) (v : (Fin M → R) × (ULift.{u} ℕ × ULift.{u} ℕ)) :
    (patRecvC R L M n).Updates mutVars ρ v ρ' ↔
      ρ' = ((ρ.update .varP v.2.1).update .varJ v.2.2).update .varC
        (Function.update (ρ.get .varC) v.2.2.down v.1) := by
  rw [Pattern.updates_iff]
  constructor
  · rintro ⟨heval, _, hframe, hguard⟩
    simp only [patRecvC, Pattern.eval_pair, Pattern.eval_arrayElem, Pattern.eval_var,
      Term.eval_var, Equiv.refl_symm, Equiv.refl_apply, matCArrayEquiv, Equiv.coe_fn_mk] at heval
    have h1 : ρ'.get .varC (ρ'.get .varJ).down = v.1 := congrArg Prod.fst heval
    have h2 : ρ'.get .varP = v.2.1 := congrArg (fun x ↦ x.2.1) heval
    have h3 : ρ'.get .varJ = v.2.2 := congrArg (fun x ↦ x.2.2) heval
    simp only [patRecvC, Pattern.arrayGuard_pair, Pattern.arrayGuard_arrayElem,
      Pattern.arrayGuard_var, Term.eval_var, matCArrayEquiv, Equiv.coe_fn_mk] at hguard
    ext τ x
    by_cases hxC : (⟨τ, x⟩ : TypedVar (matMulSig R L M n)) = ⟨.matC, .varC⟩
    · cases hxC
      rw [Valuation.update_self]
      funext k
      by_cases hk : k = v.2.2.down
      · subst hk; rw [Function.update_self, ← h3]; exact h1
      · rw [Function.update_of_ne hk]
        exact hguard.1 ⟨k⟩ (fun heqk ↦ hk (by rw [← h3]; exact congrArg ULift.down heqk))
    · rw [Valuation.update_of_ne _ _ hxC]
      by_cases hxJ : (⟨τ, x⟩ : TypedVar (matMulSig R L M n)) = ⟨.nat, .varJ⟩
      · cases hxJ; rw [Valuation.update_self]; exact h3
      · rw [Valuation.update_of_ne _ _ hxJ]
        by_cases hxP : (⟨τ, x⟩ : TypedVar (matMulSig R L M n)) = ⟨.nat, .varP⟩
        · cases hxP; rw [Valuation.update_self]; exact h2
        · rw [Valuation.update_of_ne _ _ hxP]
          apply hframe
          simp only [patRecvC, Pattern.targetVars_pair, Pattern.targetVars_arrayElem,
            Pattern.targetVars_var, Set.mem_union, Set.mem_singleton_iff]
          tauto
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [patRecvC, Pattern.eval_pair, Pattern.eval_arrayElem, Pattern.eval_var,
        Term.eval_var, Equiv.refl_symm, Equiv.refl_apply, matCArrayEquiv, Equiv.coe_fn_mk]
      have hj : (((ρ.update .varP v.2.1).update .varJ v.2.2).update .varC
          (Function.update (ρ.get .varC) v.2.2.down v.1)).get .varJ = v.2.2 := by
        rw [Valuation.update_of_ne _ _ (by simp), Valuation.update_self]
      have hp : (((ρ.update .varP v.2.1).update .varJ v.2.2).update .varC
          (Function.update (ρ.get .varC) v.2.2.down v.1)).get .varP = v.2.1 := by
        rw [Valuation.update_of_ne _ _ (by simp), Valuation.update_of_ne _ _ (by simp),
          Valuation.update_self]
      rw [Valuation.update_self, hj, hp, Function.update_self]
    · intro x hx
      simp only [patRecvC, Pattern.targetVars_pair, Pattern.targetVars_arrayElem,
        Pattern.targetVars_var, Set.mem_union, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro τ x hx
      simp only [patRecvC, Pattern.targetVars_pair, Pattern.targetVars_arrayElem,
        Pattern.targetVars_var, Set.mem_union, Set.mem_singleton_iff, not_or] at hx
      rw [Valuation.update_of_ne _ _ hx.1, Valuation.update_of_ne _ _ hx.2.2,
        Valuation.update_of_ne _ _ hx.2.1]
    · simp only [patRecvC, Pattern.arrayGuard_pair, Pattern.arrayGuard_arrayElem,
        Pattern.arrayGuard_var, Term.eval_var, matCArrayEquiv, Equiv.coe_fn_mk]
      refine ⟨fun k hk ↦ ?_, trivial, trivial⟩
      have hj : (((ρ.update .varP v.2.1).update .varJ v.2.2).update .varC
          (Function.update (ρ.get .varC) v.2.2.down v.1)).get .varJ = v.2.2 := by
        rw [Valuation.update_of_ne _ _ (by simp), Valuation.update_self]
      rw [Valuation.update_self]
      rw [hj] at hk
      exact Function.update_of_ne (fun h ↦ hk (ULift.ext h)) _ _

/-- Exact characterization of `Pattern.Updates` for the worker receive pattern `(Y_r, 0, j_r)`. -/
theorem patRecvW_updates_iff {mutVars : Set (TypedVar (matMulSig R L M n))}
    (r : Fin n) (hY : ⟨.rowL, .varY r⟩ ∈ mutVars) (hJ : ⟨.nat, .varJW r⟩ ∈ mutVars)
    (ρ ρ' : Valuation (matMulSig R L M n))
    (v : Option (Fin L → R) × (ULift.{u} ℕ × ULift.{u} ℕ)) :
    (patRecvW R L M n r).Updates mutVars ρ v ρ' ↔
      v.2.1.down = 0 ∧ ρ' = (ρ.update (.varY r) v.1).update (.varJW r) v.2.2 := by
  rw [Pattern.updates_iff]
  constructor
  · rintro ⟨heval, _, hframe, _⟩
    simp only [patRecvW, Pattern.eval_pair, Pattern.eval_var, Pattern.eval_const,
      Equiv.refl_symm, Equiv.refl_apply] at heval
    have h1 : ρ'.get (.varY r) = v.1 := congrArg Prod.fst heval
    have h2 : (⟨0⟩ : ULift.{u} ℕ) = v.2.1 := congrArg (fun x ↦ x.2.1) heval
    have h3 : ρ'.get (.varJW r) = v.2.2 := congrArg (fun x ↦ x.2.2) heval
    refine ⟨(congrArg ULift.down h2).symm, ?_⟩
    ext τ x
    by_cases hxJ : (⟨τ, x⟩ : TypedVar (matMulSig R L M n)) = ⟨.nat, .varJW r⟩
    · cases hxJ; rw [Valuation.update_self]; exact h3
    · rw [Valuation.update_of_ne _ _ hxJ]
      by_cases hxY : (⟨τ, x⟩ : TypedVar (matMulSig R L M n)) = ⟨.rowL, .varY r⟩
      · cases hxY; rw [Valuation.update_self]; exact h1
      · rw [Valuation.update_of_ne _ _ hxY]
        apply hframe
        simp only [patRecvW, Pattern.targetVars_pair, Pattern.targetVars_var,
          Pattern.targetVars_const, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
        tauto
  · rintro ⟨hz, rfl⟩
    refine ⟨?_, ?_, ?_, by simp [patRecvW, Pattern.arrayGuard_pair]⟩
    · simp only [patRecvW, Pattern.eval_pair, Pattern.eval_var, Pattern.eval_const,
        Equiv.refl_symm, Equiv.refl_apply]
      have hy : ((ρ.update (.varY r) v.1).update (.varJW r) v.2.2).get (.varY r) = v.1 := by
        rw [Valuation.update_of_ne _ _ (by simp), Valuation.update_self]
      rw [hy, Valuation.update_self]
      exact Prod.ext rfl (Prod.ext (ULift.ext hz.symm) rfl)
    · intro x hx
      simp only [patRecvW, Pattern.targetVars_pair, Pattern.targetVars_var,
        Pattern.targetVars_const, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_empty_iff_false] at hx
      rcases hx with rfl | h | rfl
      · exact hY
      · exact False.elim h
      · exact hJ
    · intro τ x hx
      simp only [patRecvW, Pattern.targetVars_pair, Pattern.targetVars_var,
        Pattern.targetVars_const, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, not_or] at hx
      rw [Valuation.update_of_ne _ _ hx.2.2, Valuation.update_of_ne _ _ hx.1]

end TermEvalLemmas

end Papers.arxiv_2110_08537
