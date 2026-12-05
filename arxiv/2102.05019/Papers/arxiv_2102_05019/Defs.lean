module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Mika Göös, Russell
   Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, Avi Wigderson, "On the Power and
   Limitations of Branch and Cut", arXiv:2102.05019, https://arxiv.org/abs/2102.05019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import CslibFrontier.Logics.Propositional.CNF.Parity
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.ParitySystem
public import CslibFrontier.Logics.Propositional.Resolution
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "On the Power and Limitations of Branch and Cut"

This module defines the proof-complexity and geometric carriers for the formalization of
Noah Fleming, Mika Göös, Russell Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan,
and Avi Wigderson, *"On the Power and Limitations of Branch and Cut"* (`arXiv:2102.05019`).

## Main definitions

* Real evaluation of integer linear inequalities (`evalReal`, `HoldsReal`, `polyOfSystem`),
  supporting hyperplanes, faces (`IsFace`), and Chvátal–Gomory cuts (`IsCGCut`,
  `IsPrimitiveCGCut`, `definitions.tex:24-27`).
* Cutting Planes (`IsCPProof`, `CPRefutableInSize`) over arbitrary integer inequality systems,
  bridged to `Cslib.Logic.PL.CuttingPlanes.IsProof` on CNF formulas (`cnfSystem`).
* Stabbing Planes (`SPTree`, `SPTree.IsRefutation`, `SPTree.IsPathlike`, `SPTree.IsFacelike`,
  `definitions.tex:61-72`, `ConversionToLinSP.tex:8-17`).
* Resolution depth (`ResDerivesInDepth`, `ResRefutableInDepth`) and Prover–Adversary games
  (`ProverStrategy`, `ProverWins`, `DepthLift.tex:16-26`).
* Top-down Semantic Cutting Planes (`RealHalfspace`, `SCPDAG`, `SCPRefutableInDepth`,
  `IsGoodHalfspace`, `restrictHalfspace`, `DepthBoundsSetup.tex:40-61`).
* Gadget lifting (`xor4Lift`, `DepthLift.tex:3-7`), bipartite boundary expansion
  (`IsBoundaryExpander`, `DirectDepthBound.tex:10-16`), and `DeepProofsConjecture`
  (`intro.tex:229-231`).
-/

public section

namespace Papers.arxiv_2102_05019

open Cslib Cslib.Logic.PL Finset

/-! ### Integer Linear Inequalities, Polytopes, Faces, and CG Cuts -/

/-- The `{0, 1}` real indicator vector of a Boolean assignment. -/
@[expose] def boolVec {n : ℕ} (σ : Fin n → Bool) : Fin n → ℝ :=
  fun i => if σ i then 1 else 0

theorem boolVec_eq_ite {n : ℕ} (σ : Fin n → Bool) (i : Fin n) :
    boolVec σ i = if σ i = true then 1 else 0 := rfl

@[simp] theorem boolVec_apply_true {n : ℕ} {σ : Fin n → Bool} {i : Fin n} (h : σ i = true) :
    boolVec σ i = 1 := by
  simp [boolVec, h]

@[simp] theorem boolVec_apply_false {n : ℕ} {σ : Fin n → Bool} {i : Fin n} (h : σ i = false) :
    boolVec σ i = 0 := by
  simp [boolVec, h]

theorem boolVec_mem_Icc {n : ℕ} (σ : Fin n → Bool) (i : Fin n) :
    0 ≤ boolVec σ i ∧ boolVec σ i ≤ 1 := by
  cases h : σ i <;> simp [boolVec, h]

/-- Evaluation of the left-hand side `∑ i, a_i x_i` of an integer linear inequality on `ℝ^n`. -/
@[expose] def evalReal {n : ℕ} (I : Ineq (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (I.coeff i : ℝ) * x i

theorem evalReal_eq_sum {n : ℕ} (I : Ineq (Fin n)) (x : Fin n → ℝ) :
    evalReal I x = ∑ i : Fin n, (I.coeff i : ℝ) * x i := rfl

/-- A real vector `x ∈ ℝ^n` satisfies `I` (`∑ i, a_i x_i ≥ b`). -/
@[expose] def HoldsReal {n : ℕ} (I : Ineq (Fin n)) (x : Fin n → ℝ) : Prop :=
  (I.bound : ℝ) ≤ evalReal I x

theorem holdsReal_iff {n : ℕ} (I : Ineq (Fin n)) (x : Fin n → ℝ) :
    HoldsReal I x ↔ (I.bound : ℝ) ≤ evalReal I x := Iff.rfl

/-- The closed halfspace `{x ∈ ℝ^n | a·x ≥ b}` defined by an integer linear inequality. -/
@[expose] def halfspaceOfIneq {n : ℕ} (I : Ineq (Fin n)) : Set (Fin n → ℝ) :=
  {x | HoldsReal I x}

@[simp] theorem mem_halfspaceOfIneq {n : ℕ} {I : Ineq (Fin n)} {x : Fin n → ℝ} :
    x ∈ halfspaceOfIneq I ↔ HoldsReal I x := Iff.rfl

/-- The integer negation `a·x ≤ b - 1` (written `-a·x ≥ 1 - b`) of `a·x ≥ b`. -/
@[expose] noncomputable def intNeg {n : ℕ} (I : Ineq (Fin n)) : Ineq (Fin n) :=
  ⟨-I.coeff, 1 - I.bound⟩

@[simp] theorem intNeg_coeff {n : ℕ} (I : Ineq (Fin n)) : (intNeg I).coeff = -I.coeff := rfl

@[simp] theorem intNeg_bound {n : ℕ} (I : Ineq (Fin n)) : (intNeg I).bound = 1 - I.bound := rfl

/-- The maximum absolute value of a variable coefficient in an integer linear inequality. -/
@[expose] def maxCoeffIneq {n : ℕ} (I : Ineq (Fin n)) : ℕ :=
  Finset.univ.sup fun i => (I.coeff i).natAbs

theorem maxCoeffIneq_eq_sup {n : ℕ} (I : Ineq (Fin n)) :
    maxCoeffIneq I = Finset.univ.sup fun i => (I.coeff i).natAbs := rfl

/-- The polyhedron cut out by a finite list of integer linear inequalities. -/
@[expose] def polyOfSystem {n : ℕ} (Γ : List (Ineq (Fin n))) : Set (Fin n → ℝ) :=
  {x | ∀ I ∈ Γ, HoldsReal I x}

theorem mem_polyOfSystem {n : ℕ} {Γ : List (Ineq (Fin n))} {x : Fin n → ℝ} :
    x ∈ polyOfSystem Γ ↔ ∀ I ∈ Γ, HoldsReal I x := Iff.rfl

/-- The box inequalities `0 ≤ x_i ≤ 1` (`x_i ≥ 0` and `-x_i ≥ -1`) for all `i : Fin n`. -/
@[expose] noncomputable def unitCubeIneqs (n : ℕ) : List (Ineq (Fin n)) :=
  (List.finRange n).flatMap fun i => [Ineq.nonneg i, Ineq.leOne i]

/-- The system of integer linear inequalities encoding a CNF formula (`definitions.tex:32-36`):
box inequalities `0 ≤ x_i ≤ 1` together with the clause inequalities `c.toIneq`. -/
@[expose] noncomputable def cnfSystem {n : ℕ} (φ : CNF (Fin n)) : List (Ineq (Fin n)) :=
  unitCubeIneqs n ++ φ.map Clause.toIneq

@[simp] theorem evalReal_zero {n : ℕ} (x : Fin n → ℝ) :
    evalReal (0 : Ineq (Fin n)) x = 0 := by
  simp [evalReal]

@[simp] theorem evalReal_add {n : ℕ} (I J : Ineq (Fin n)) (x : Fin n → ℝ) :
    evalReal (I + J) x = evalReal I x + evalReal J x := by
  simp only [evalReal, Ineq.coeff_add, Finsupp.add_apply, Int.cast_add, add_mul,
    Finset.sum_add_distrib]

@[simp] theorem evalReal_neg {n : ℕ} (I : Ineq (Fin n)) (x : Fin n → ℝ) :
    evalReal (-I) x = -evalReal I x := by
  simp only [evalReal, Ineq.coeff_neg, Finsupp.neg_apply, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib]

@[simp] theorem evalReal_nsmul {n : ℕ} (c : ℕ) (I : Ineq (Fin n)) (x : Fin n → ℝ) :
    evalReal (c • I) x = (c : ℝ) * evalReal I x := by
  simp only [evalReal, Ineq.coeff_nsmul, Finsupp.smul_apply, nsmul_eq_mul, Int.cast_mul,
    Int.cast_natCast, mul_assoc, ← Finset.mul_sum]

@[simp] theorem evalReal_contra {n : ℕ} (x : Fin n → ℝ) :
    evalReal (Ineq.contra : Ineq (Fin n)) x = 0 := by
  simp [evalReal]

@[simp] theorem evalReal_intNeg {n : ℕ} (I : Ineq (Fin n)) (x : Fin n → ℝ) :
    evalReal (intNeg I) x = -evalReal I x := by
  simp only [evalReal, intNeg, Finsupp.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

theorem holdsReal_intNeg_iff {n : ℕ} (I : Ineq (Fin n)) (x : Fin n → ℝ) :
    HoldsReal (intNeg I) x ↔ evalReal I x ≤ (I.bound : ℝ) - 1 := by
  rw [HoldsReal, evalReal_intNeg]
  simp only [intNeg, Int.cast_sub, Int.cast_one]
  constructor <;> intro h <;> linarith

@[simp] theorem intNeg_intNeg {n : ℕ} (I : Ineq (Fin n)) : intNeg (intNeg I) = I := by
  ext v
  · simp [intNeg]
  · simp only [intNeg]; ring

theorem holdsReal_contra_iff {n : ℕ} (x : Fin n → ℝ) :
    ¬ HoldsReal (Ineq.contra : Ineq (Fin n)) x := by
  simp [HoldsReal]

theorem evalReal_boolVec {n : ℕ} (I : Ineq (Fin n)) (σ : Fin n → Bool) :
    evalReal I (boolVec σ) = (I.lhs σ : ℝ) := by
  rw [evalReal, Ineq.lhs_eq_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : σ i <;> simp [boolVec, h]

theorem holdsReal_boolVec_iff {n : ℕ} (I : Ineq (Fin n)) (σ : Fin n → Bool) :
    HoldsReal I (boolVec σ) ↔ I.Holds σ := by
  rw [HoldsReal, evalReal_boolVec, Ineq.Holds, Int.cast_le]

theorem holdsReal_nonneg_iff {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    HoldsReal (Ineq.nonneg i) x ↔ 0 ≤ x i := by
  simp [HoldsReal, evalReal, Ineq.nonneg, Finsupp.single_apply]

theorem holdsReal_leOne_iff {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    HoldsReal (Ineq.leOne i) x ↔ x i ≤ 1 := by
  simp only [HoldsReal, evalReal, Ineq.leOne, Finsupp.single_apply, Int.cast_neg, Int.cast_one]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_le_neg_iff]
  · intro j _ hji; simp [hji.symm]
  · intro h; exact (h (Finset.mem_univ i)).elim

theorem mem_unitCubeIneqs_iff {n : ℕ} {I : Ineq (Fin n)} :
    I ∈ unitCubeIneqs n ↔ ∃ i : Fin n, I = Ineq.nonneg i ∨ I = Ineq.leOne i := by
  simp [unitCubeIneqs]

theorem mem_polyOfSystem_unitCubeIneqs_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ polyOfSystem (unitCubeIneqs n) ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1 := by
  simp only [polyOfSystem, Set.mem_ofPred_eq, mem_unitCubeIneqs_iff, forall_exists_index]
  constructor
  · intro h i
    exact ⟨(holdsReal_nonneg_iff i x).1 (h _ i (Or.inl rfl)),
      (holdsReal_leOne_iff i x).1 (h _ i (Or.inr rfl))⟩
  · rintro h I i (rfl | rfl)
    · exact (holdsReal_nonneg_iff i x).2 (h i).1
    · exact (holdsReal_leOne_iff i x).2 (h i).2

theorem mem_polyOfSystem_cnfSystem_iff {n : ℕ} {φ : CNF (Fin n)} {x : Fin n → ℝ} :
    x ∈ polyOfSystem (cnfSystem φ) ↔
      (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ c ∈ φ, HoldsReal c.toIneq x := by
  have hcube := mem_polyOfSystem_unitCubeIneqs_iff (x := x)
  constructor
  · intro hx
    refine ⟨hcube.1 fun I hI => hx I (List.mem_append_left _ hI), fun c hc =>
      hx c.toIneq (List.mem_append_right _ (List.mem_map_of_mem hc))⟩
  · rintro ⟨h1, h2⟩ I hI
    rcases List.mem_append.1 hI with hbox | hcl
    · exact hcube.2 h1 I hbox
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
      exact h2 c hc

theorem polyOfSystem_cons {n : ℕ} (I : Ineq (Fin n)) (Γ : List (Ineq (Fin n))) :
    polyOfSystem (I :: Γ) = polyOfSystem Γ ∩ halfspaceOfIneq I := by
  ext x
  simp [polyOfSystem, halfspaceOfIneq, and_comm]

theorem polyOfSystem_mono {n : ℕ} {Γ Δ : List (Ineq (Fin n))} (h : ∀ I ∈ Γ, I ∈ Δ) :
    polyOfSystem Δ ⊆ polyOfSystem Γ :=
  fun _ hx I hI => hx I (h I hI)

theorem natAbs_coeff_le_maxCoeffIneq {n : ℕ} (I : Ineq (Fin n)) (i : Fin n) :
    (I.coeff i).natAbs ≤ maxCoeffIneq I :=
  Finset.le_sup (f := fun j => (I.coeff j).natAbs) (Finset.mem_univ i)

theorem maxCoeffIneq_intNeg {n : ℕ} (I : Ineq (Fin n)) :
    maxCoeffIneq (intNeg I) = maxCoeffIneq I := by
  simp [maxCoeffIneq, intNeg]

/-- A real linear inequality `a·x ≥ b` is valid for a set `P ⊆ ℝ^n`. -/
@[expose] def IsValidIneq {n : ℕ} (P : Set (Fin n → ℝ)) (a : Fin n → ℝ) (b : ℝ) : Prop :=
  ∀ x ∈ P, b ≤ ∑ i : Fin n, a i * x i

/-- A hyperplane `a·x = b` is supporting for `P` (`definitions.tex:22`) when `a·x ≥ b` is valid
on `P` and attained by some point of `P`. -/
@[expose] def IsSupporting {n : ℕ} (P : Set (Fin n → ℝ)) (a : Fin n → ℝ) (b : ℝ) : Prop :=
  IsValidIneq P a b ∧ ∃ x ∈ P, ∑ i : Fin n, a i * x i = b

/-- A face of `P ⊆ ℝ^n` (`definitions.tex:22`): either `∅`, or the intersection of `P` with a
supporting hyperplane `{x | a·x = b}` where `a·x ≥ b` is valid on `P`. -/
@[expose] def IsFace {n : ℕ} (P F : Set (Fin n → ℝ)) : Prop :=
  F = ∅ ∨ ∃ (a : Fin n → ℝ) (b : ℝ), IsValidIneq P a b ∧ F = P ∩ {x | ∑ i, a i * x i = b}

theorem isFace_empty {n : ℕ} (P : Set (Fin n → ℝ)) : IsFace P ∅ :=
  Or.inl rfl

theorem isFace_self {n : ℕ} (P : Set (Fin n → ℝ)) : IsFace P P := by
  right
  refine ⟨0, 0, fun _ _ => by simp, ?_⟩
  ext x
  simp

/-- A Chvátal–Gomory (CG) cut for `P` (`definitions.tex:24-27`, standard integral-vector form):
`a·x ≥ ⌈b⌉` for an integer vector `a ∈ ℤ^n` and real `b` such that `a·x ≥ b` is valid for `P`. -/
@[expose] def IsCGCut {n : ℕ} (P : Set (Fin n → ℝ)) (I : Ineq (Fin n)) : Prop :=
  ∃ b : ℝ, IsValidIneq P (fun i => (I.coeff i : ℝ)) b ∧ I.bound = ⌈b⌉

/-- A primitive Chvátal–Gomory cut for `P` (`definitions.tex:25`), additionally requiring that
the integer coefficients of `a` are relatively prime (`gcd = 1`). -/
@[expose] def IsPrimitiveCGCut {n : ℕ} (P : Set (Fin n → ℝ)) (I : Ineq (Fin n)) : Prop :=
  IsCGCut P I ∧ (Finset.univ.gcd fun i : Fin n => (I.coeff i).natAbs) = 1

/-- Single-step CG derivation `P ⊢ P'` (`definitions.tex:29`): `P' = P ∩ H` for a CG cut `H`. -/
@[expose] def CGDerives {n : ℕ} (P P' : Set (Fin n → ℝ)) : Prop :=
  ∃ I : Ineq (Fin n), IsCGCut P I ∧ P' = P ∩ halfspaceOfIneq I

/-! ### Cutting Planes over General Integer Inequality Systems -/

/-- A Cutting Planes derivation from a finite list `Γ` of integer linear inequalities
(`intro.tex:19-26`, `definitions.tex:16-18`), listed from its last line to its first. -/
inductive IsCPProof {n : ℕ} (Γ : List (Ineq (Fin n))) : List (Ineq (Fin n)) → Prop
  /-- Empty derivation. -/
  | nil : IsCPProof Γ []
  /-- An initial inequality from `Γ`. -/
  | hyp {ls : List (Ineq (Fin n))} {I : Ineq (Fin n)} (h : IsCPProof Γ ls) (hI : I ∈ Γ) :
      IsCPProof Γ (I :: ls)
  /-- Sum of two previously derived inequalities. -/
  | add {ls : List (Ineq (Fin n))} {I J : Ineq (Fin n)} (h : IsCPProof Γ ls)
      (hI : I ∈ ls) (hJ : J ∈ ls) : IsCPProof Γ ((I + J) :: ls)
  /-- Multiplication of a previously derived inequality by a positive integer. -/
  | smul {ls : List (Ineq (Fin n))} {I : Ineq (Fin n)} (h : IsCPProof Γ ls)
      (c : ℕ) (hc : 0 < c) (hI : I ∈ ls) : IsCPProof Γ ((c • I) :: ls)
  /-- Rounded division by a positive integer dividing all variable coefficients. -/
  | div {ls : List (Ineq (Fin n))} {I : Ineq (Fin n)} (h : IsCPProof Γ ls)
      (c : ℕ) (hc : 0 < c) (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v) (hI : I ∈ ls) :
      IsCPProof Γ (I.div c :: ls)

/-- `I` is Cutting-Planes derivable from `Γ` in at most `s` lines. -/
@[expose] def CPDerivableInSize {n : ℕ} (Γ : List (Ineq (Fin n))) (I : Ineq (Fin n))
    (s : ℕ) : Prop :=
  ∃ ls, IsCPProof Γ ls ∧ I ∈ ls ∧ ls.length ≤ s

/-- `Γ` has a Cutting Planes refutation (`0 ≥ 1`) in at most `s` lines. -/
@[expose] def CPRefutableInSize {n : ℕ} (Γ : List (Ineq (Fin n))) (s : ℕ) : Prop :=
  CPDerivableInSize Γ Ineq.contra s

namespace IsCPProof

variable {n : ℕ} {Γ Δ : List (Ineq (Fin n))} {ls ls' : List (Ineq (Fin n))}

theorem append (h : IsCPProof Γ ls) (h' : IsCPProof Γ ls') : IsCPProof Γ (ls ++ ls') := by
  induction h with
  | nil => exact h'
  | hyp _ hI ih => exact ih.hyp hI
  | add _ hI hJ ih =>
    exact ih.add (List.mem_append_left _ hI) (List.mem_append_left _ hJ)
  | smul _ c hc hI ih => exact ih.smul c hc (List.mem_append_left _ hI)
  | div _ c hc hdvd hI ih => exact ih.div c hc hdvd (List.mem_append_left _ hI)

theorem mono (h : IsCPProof Γ ls) (hsub : ∀ I ∈ Γ, I ∈ Δ) : IsCPProof Δ ls := by
  induction h with
  | nil => exact .nil
  | hyp _ hI ih => exact ih.hyp (hsub _ hI)
  | add _ hI hJ ih => exact ih.add hI hJ
  | smul _ c hc hI ih => exact ih.smul c hc hI
  | div _ c hc hdvd hI ih => exact ih.div c hc hdvd hI

/-- Every Cutting Planes proof from `cnfSystem φ` is a `Cslib.Logic.PL.CuttingPlanes.IsProof`
from `φ.toIneqs`. -/
theorem toCslib {φ : CNF (Fin n)} (h : IsCPProof (cnfSystem φ) ls) :
    CuttingPlanes.IsProof φ.toIneqs ls := by
  induction h with
  | nil => exact .nil
  | hyp _ hI ih =>
    rcases List.mem_append.1 hI with hbox | hcl
    · rcases mem_unitCubeIneqs_iff.1 hbox with ⟨i, rfl | rfl⟩
      · exact ih.nonneg i
      · exact ih.leOne i
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
      exact ih.hyp (CNF.toIneq_mem_toIneqs hc)
  | add _ hI hJ ih => exact ih.add hI hJ
  | smul _ c hc hI ih => exact ih.smul c hc hI
  | div _ c hc hdvd hI ih => exact ih.div c hc hdvd hI

/-- Conversely, every `Cslib.Logic.PL.CuttingPlanes.IsProof` from `φ.toIneqs` is an `IsCPProof`
from `cnfSystem φ`. -/
theorem ofCslib {φ : CNF (Fin n)} (h : CuttingPlanes.IsProof φ.toIneqs ls) :
    IsCPProof (cnfSystem φ) ls := by
  induction h with
  | nil => exact .nil
  | hyp _ hI ih =>
    obtain ⟨c, hc, rfl⟩ := hI
    exact ih.hyp (List.mem_append_right _ (List.mem_map_of_mem hc))
  | nonneg _ v ih =>
    exact ih.hyp (List.mem_append_left _ (mem_unitCubeIneqs_iff.2 ⟨v, Or.inl rfl⟩))
  | leOne _ v ih =>
    exact ih.hyp (List.mem_append_left _ (mem_unitCubeIneqs_iff.2 ⟨v, Or.inr rfl⟩))
  | add _ hI hJ ih => exact ih.add hI hJ
  | smul _ c hc hI ih => exact ih.smul c hc hI
  | div _ c hc hdvd hI ih => exact ih.div c hc hdvd hI

end IsCPProof

/-- On CNF systems, `CPRefutableInSize (cnfSystem φ) s` coincides with
`Cslib.Logic.PL.CuttingPlanes.RefutableInSize φ.toIneqs s`. -/
theorem cpRefutableInSize_cnfSystem_iff {n s : ℕ} {φ : CNF (Fin n)} :
    CPRefutableInSize (cnfSystem φ) s ↔ CuttingPlanes.RefutableInSize φ.toIneqs s := by
  constructor
  · rintro ⟨ls, h, hc, hlen⟩
    exact ⟨ls, h.toCslib, hc, hlen⟩
  · rintro ⟨ls, h, hc, hlen⟩
    exact ⟨ls, IsCPProof.ofCslib h, hc, hlen⟩

/-! ### Stabbing Planes, Pathlike SP, and Facelike SP -/

/-- A non-negative real linear combination of the inequalities in `Γ` yielding `0 ≥ 1`
(`definitions.tex:66`). -/
@[expose] def IsFarkasRefutation {n : ℕ} (Γ : List (Ineq (Fin n))) : Prop :=
  ∃ w : Fin Γ.length → ℝ,
    (∀ j, 0 ≤ w j) ∧
    (∀ i : Fin n, ∑ j : Fin Γ.length, w j * (Γ[j].coeff i : ℝ) = 0) ∧
    ∑ j : Fin Γ.length, w j * (Γ[j].bound : ℝ) = 1

theorem isFarkasRefutation_of_pos {n : ℕ} {Γ : List (Ineq (Fin n))} {w : Fin Γ.length → ℝ}
    (hw : ∀ j, 0 ≤ w j)
    (h0 : ∀ i : Fin n, ∑ j : Fin Γ.length, w j * (Γ[j].coeff i : ℝ) = 0)
    (hpos : 0 < ∑ j : Fin Γ.length, w j * (Γ[j].bound : ℝ)) :
    IsFarkasRefutation Γ := by
  set S := ∑ j : Fin Γ.length, w j * (Γ[j].bound : ℝ)
  refine ⟨fun j => S⁻¹ * w j, fun j => mul_nonneg (inv_nonneg.2 hpos.le) (hw j), fun i => ?_, ?_⟩
  · simp_rw [mul_assoc, ← Finset.mul_sum, h0 i, mul_zero]
  · simp_rw [mul_assoc, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hpos.ne'

theorem polyOfSystem_eq_empty_of_isFarkasRefutation {n : ℕ} {Γ : List (Ineq (Fin n))}
    (h : IsFarkasRefutation Γ) : polyOfSystem Γ = ∅ := by
  obtain ⟨w, hw, hcoeff, hbound⟩ := h
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have h1 : ∑ j : Fin Γ.length, w j * (Γ[j].bound : ℝ) ≤
      ∑ j : Fin Γ.length, w j * evalReal Γ[j] x := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (hx Γ[j] (List.getElem_mem j.isLt)) (hw j)
  have h2 : ∑ j : Fin Γ.length, w j * evalReal Γ[j] x = 0 := by
    simp only [evalReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ j : Fin Γ.length, w j * ((Γ[j].coeff i : ℝ) * x i) =
        (∑ j : Fin Γ.length, w j * (Γ[j].coeff i : ℝ)) * x i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hcoeff i, zero_mul]
  linarith

theorem isFarkasRefutation_mono {n : ℕ} {Γ Δ : List (Ineq (Fin n))}
    (hsub : ∀ I ∈ Γ, I ∈ Δ) (h : IsFarkasRefutation Γ) : IsFarkasRefutation Δ := by
  classical
  obtain ⟨w, hw, hcoeff, hbound⟩ := h
  have hex : ∀ j : Fin Γ.length, ∃ k : Fin Δ.length, Δ[k] = Γ[j] := fun j => by
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem (hsub Γ[j] (List.getElem_mem j.isLt))
    exact ⟨⟨k, hk⟩, hEq⟩
  choose f hf using hex
  refine ⟨fun k => ∑ j : Fin Γ.length with f j = k, w j,
    fun k => Finset.sum_nonneg fun j _ => hw j, fun i => ?_, ?_⟩
  · trans ∑ j : Fin Γ.length, w j * (Γ[j].coeff i : ℝ)
    · simp_rw [Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j hj => ?_
      rw [← (Finset.mem_filter.1 hj).2, hf j]
    · exact hcoeff i
  · trans ∑ j : Fin Γ.length, w j * (Γ[j].bound : ℝ)
    · simp_rw [Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j hj => ?_
      rw [← (Finset.mem_filter.1 hj).2, hf j]
    · exact hbound

/-- A binary query tree of a Stabbing Planes refutation (`definitions.tex:61-72`).
An internal node `branch q l r` splits on `(a·x ≤ b - 1, a·x ≥ b)`, i.e. `(intNeg q, q)`. -/
inductive SPTree (n : ℕ) : Type
  /-- A leaf node refuted by a non-negative linear combination yielding `0 ≥ 1`. -/
  | leaf : SPTree n
  /-- An internal query node branching left on `intNeg query` and right on `query`. -/
  | branch (query : Ineq (Fin n)) (left right : SPTree n) : SPTree n

namespace SPTree

variable {n : ℕ}

/-- Number of leaves of an SP tree (`f(1) = 1`, `f(branch) = f(l) + f(r)`). -/
@[expose] def leafCount : SPTree n → ℕ
  | .leaf => 1
  | .branch _ l r => l.leafCount + r.leafCount

@[simp] theorem leafCount_leaf : (SPTree.leaf : SPTree n).leafCount = 1 := rfl

@[simp] theorem leafCount_branch (q : Ineq (Fin n)) (l r : SPTree n) :
    (SPTree.branch q l r).leafCount = l.leafCount + r.leafCount := rfl

/-- Number of internal query nodes of an SP tree. -/
@[expose, simp] def queryCount : SPTree n → ℕ
  | .leaf => 0
  | .branch _ l r => 1 + l.queryCount + r.queryCount

/-- Depth (height) of an SP tree. -/
@[expose, simp] def depth : SPTree n → ℕ
  | .leaf => 0
  | .branch _ l r => 1 + max l.depth r.depth

/-- Maximum absolute value of any variable coefficient appearing in any query of the tree. -/
@[expose] def maxCoeff : SPTree n → ℕ
  | .leaf => 0
  | .branch q l r => max (maxCoeffIneq q) (max l.maxCoeff r.maxCoeff)

@[simp] theorem maxCoeff_leaf : (SPTree.leaf : SPTree n).maxCoeff = 0 := rfl

@[simp] theorem maxCoeff_branch (q : Ineq (Fin n)) (l r : SPTree n) :
    (SPTree.branch q l r).maxCoeff = max (maxCoeffIneq q) (max l.maxCoeff r.maxCoeff) := rfl

theorem leafCount_pos (T : SPTree n) : 0 < T.leafCount := by
  induction T with
  | leaf => simp
  | branch _ _ _ ihl ihr => simp; omega

theorem leafCount_eq_queryCount_add_one (T : SPTree n) :
    T.leafCount = T.queryCount + 1 := by
  induction T with
  | leaf => simp
  | branch _ _ _ ihl ihr => simp; omega

/-- Validity of an SP tree as a refutation of `Γ`: every leaf is refuted by a Farkas combination
of `Γ` and the inequalities on the root-to-leaf path (`definitions.tex:63-67`). -/
@[expose] def IsRefutation : List (Ineq (Fin n)) → SPTree n → Prop
  | Γ, .leaf => IsFarkasRefutation Γ
  | Γ, .branch q l r => l.IsRefutation (intNeg q :: Γ) ∧ r.IsRefutation (q :: Γ)

@[simp] theorem isRefutation_leaf {Γ : List (Ineq (Fin n))} :
    (SPTree.leaf : SPTree n).IsRefutation Γ ↔ IsFarkasRefutation Γ := Iff.rfl

theorem isRefutation_branch {Γ : List (Ineq (Fin n))} {q : Ineq (Fin n)} {l r : SPTree n} :
    (SPTree.branch q l r).IsRefutation Γ ↔
      l.IsRefutation (intNeg q :: Γ) ∧ r.IsRefutation (q :: Γ) := Iff.rfl

theorem IsRefutation.mono {Γ Δ : List (Ineq (Fin n))} {T : SPTree n}
    (hsub : ∀ I ∈ Γ, I ∈ Δ) (h : T.IsRefutation Γ) : T.IsRefutation Δ := by
  induction T generalizing Γ Δ with
  | leaf => exact isFarkasRefutation_mono hsub h
  | branch q l r ihl ihr =>
    exact ⟨ihl (fun I hI => by
        rcases List.mem_cons.1 hI with rfl | hI
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub I hI)) h.1,
      ihr (fun I hI => by
        rcases List.mem_cons.1 hI with rfl | hI
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub I hI)) h.2⟩

/-- A Stabbing Planes query `(a·x ≤ b - 1, a·x ≥ b)` is pathlike at `P`
(`ConversionToLinSP.tex:15-17`) if at least one child polytope is empty. -/
@[expose] def IsPathlikeQuery (P : Set (Fin n → ℝ)) (q : Ineq (Fin n)) : Prop :=
  P ∩ halfspaceOfIneq (intNeg q) = ∅ ∨ P ∩ halfspaceOfIneq q = ∅

/-- A Stabbing Planes query `(a·x ≤ b - 1, a·x ≥ b)` is facelike at `P`
(`ConversionToLinSP.tex:8-11`) if at least one child polytope is empty or a face of `P`. -/
@[expose] def IsFacelikeQuery (P : Set (Fin n → ℝ)) (q : Ineq (Fin n)) : Prop :=
  IsFace P (P ∩ halfspaceOfIneq (intNeg q)) ∨ IsFace P (P ∩ halfspaceOfIneq q)

theorem IsPathlikeQuery.isFacelikeQuery {P : Set (Fin n → ℝ)} {q : Ineq (Fin n)}
    (h : IsPathlikeQuery P q) : IsFacelikeQuery P q := by
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)

/-- Every query in an SP tree is pathlike at its corresponding node polytope. -/
@[expose] def IsPathlike : List (Ineq (Fin n)) → SPTree n → Prop
  | _, .leaf => True
  | Γ, .branch q l r =>
      IsPathlikeQuery (polyOfSystem Γ) q ∧
      l.IsPathlike (intNeg q :: Γ) ∧ r.IsPathlike (q :: Γ)

/-- Every query in an SP tree is facelike at its corresponding node polytope. -/
@[expose] def IsFacelike : List (Ineq (Fin n)) → SPTree n → Prop
  | _, .leaf => True
  | Γ, .branch q l r =>
      IsFacelikeQuery (polyOfSystem Γ) q ∧
      l.IsFacelike (intNeg q :: Γ) ∧ r.IsFacelike (q :: Γ)

theorem IsPathlike.isFacelike {Γ : List (Ineq (Fin n))} {T : SPTree n}
    (h : T.IsPathlike Γ) : T.IsFacelike Γ := by
  induction T generalizing Γ with
  | leaf => trivial
  | branch q l r ihl ihr => exact ⟨h.1.isFacelikeQuery, ihl h.2.1, ihr h.2.2⟩

theorem IsPathlike.mono {Γ Δ : List (Ineq (Fin n))} {T : SPTree n}
    (hsub : polyOfSystem Δ ⊆ polyOfSystem Γ) (h : T.IsPathlike Γ) : T.IsPathlike Δ := by
  induction T generalizing Γ Δ with
  | leaf => trivial
  | branch q l r ihl ihr =>
    refine ⟨?_, ihl ?_ h.2.1, ihr ?_ h.2.2⟩
    · rcases h.1 with hL | hR
      · exact Or.inl (Set.eq_empty_of_subset (Set.inter_subset_inter_left _ hsub) hL)
      · exact Or.inr (Set.eq_empty_of_subset (Set.inter_subset_inter_left _ hsub) hR)
    · rw [polyOfSystem_cons, polyOfSystem_cons]
      exact Set.inter_subset_inter_left _ hsub
    · rw [polyOfSystem_cons, polyOfSystem_cons]
      exact Set.inter_subset_inter_left _ hsub

end SPTree

/-! ### Resolution Depth and Prover–Adversary Games -/

/-- A partial assignment `ρ ∈ {0, 1, *}^n`, with `none` representing `*` (free). -/
abbrev PartialAssign (n : ℕ) := Fin n → Option Bool

/-- The set of coordinates fixed by a partial assignment `ρ`. -/
@[expose] def fixSet {n : ℕ} (ρ : PartialAssign n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (ρ i).isSome

/-- The set of coordinates left free by a partial assignment `ρ`. -/
@[expose] def freeSet {n : ℕ} (ρ : PartialAssign n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (ρ i).isNone

@[simp] theorem mem_fixSet {n : ℕ} {ρ : PartialAssign n} {i : Fin n} :
    i ∈ fixSet ρ ↔ (ρ i).isSome := by
  simp [fixSet]

@[simp] theorem fixSet_none {n : ℕ} : fixSet (fun _ : Fin n => none) = ∅ := by
  ext i
  simp [fixSet]

@[simp] theorem mem_freeSet {n : ℕ} {ρ : PartialAssign n} {i : Fin n} :
    i ∈ freeSet ρ ↔ ρ i = none := by
  simp [freeSet]

/-- Extending a partial assignment `ρ` by `τ` (preferring `ρ` where already fixed, or applying
`τ` on free coordinates). -/
@[expose] def extendPartial {n : ℕ} (ρ τ : PartialAssign n) : PartialAssign n :=
  fun i => match ρ i with
    | some b => some b
    | none => τ i

@[simp] theorem extendPartial_of_some {n : ℕ} {ρ τ : PartialAssign n} {i : Fin n} {b : Bool}
    (h : ρ i = some b) : extendPartial ρ τ i = some b := by
  simp [extendPartial, h]

@[simp] theorem extendPartial_of_none {n : ℕ} {ρ τ : PartialAssign n} {i : Fin n}
    (h : ρ i = none) : extendPartial ρ τ i = τ i := by
  simp [extendPartial, h]

theorem extendPartial_eq_or {n : ℕ} (ρ τ : PartialAssign n) (i : Fin n) :
    extendPartial ρ τ i = (ρ i).or (τ i) := by
  cases h : ρ i <;> simp [extendPartial, h]

/-- Resolution derivability in DAG depth at most `d` (`definitions.tex:6-14`), allowing
Resolution and Weakening rules. -/
inductive ResDerivesInDepth {V : Type*} [DecidableEq V] (φ : CNF V) : Clause V → ℕ → Prop
  /-- An axiom clause from `φ` has depth `0`. -/
  | mem {c : Clause V} (hc : c ∈ φ) : ResDerivesInDepth φ c 0
  /-- Weakening rule: `c' ⊇ c`. -/
  | weaken {c c' : Clause V} {d : ℕ} (h : ResDerivesInDepth φ c d) (hsub : ∀ l ∈ c, l ∈ c') :
      ResDerivesInDepth φ c' (d + 1)
  /-- Resolution rule on pivot `v`. -/
  | resolvent {c₁ c₂ : Clause V} {d₁ d₂ : ℕ} (v : V)
      (h₁ : ResDerivesInDepth φ c₁ d₁) (h₂ : ResDerivesInDepth φ c₂ d₂)
      (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
      ResDerivesInDepth φ (c₁.resolvent c₂ v) (max d₁ d₂ + 1)

/-- `φ` has a Resolution refutation of depth at most `d`. -/
@[expose] def ResRefutableInDepth {V : Type*} [DecidableEq V] (φ : CNF V) (d : ℕ) : Prop :=
  ∃ d' ≤ d, ResDerivesInDepth φ [] d'

/-- A Prover strategy in the Prover–Adversary game (`DepthLift.tex:16-26`): a decision tree
querying variables until the current partial assignment falsifies some clause of `φ`. -/
inductive ProverStrategy (n : ℕ) : Type
  /-- Stop and claim a clause of `φ` is falsified. -/
  | stop : ProverStrategy n
  /-- Query variable `i` and branch on the Adversary's answer `false` / `true`. -/
  | query (i : Fin n) (onFalse onTrue : ProverStrategy n) : ProverStrategy n

namespace ProverStrategy

/-- Depth (worst-case number of rounds) of a Prover strategy. -/
@[expose] def depth {n : ℕ} : ProverStrategy n → ℕ
  | .stop => 0
  | .query _ l r => 1 + max l.depth r.depth

@[simp] theorem depth_stop {n : ℕ} : (ProverStrategy.stop : ProverStrategy n).depth = 0 := rfl

@[simp] theorem depth_query {n : ℕ} (i : Fin n) (l r : ProverStrategy n) :
    (ProverStrategy.query i l r).depth = 1 + max l.depth r.depth := rfl

/-- A Prover strategy is winning for `φ` starting from partial assignment `ρ` if every play
ends at a partial assignment falsifying some clause of `φ`. -/
@[expose] def WinsFrom {n : ℕ} (φ : CNF (Fin n)) (ρ : PartialAssign n) : ProverStrategy n → Prop
  | .stop => ∃ c ∈ φ, ∀ l ∈ c, ρ l.1 = some (!l.2)
  | .query i l r =>
      ρ i = none ∧
      WinsFrom φ (Function.update ρ i (some false)) l ∧
      WinsFrom φ (Function.update ρ i (some true)) r

end ProverStrategy

/-- Prover can win the Prover–Adversary game on `φ` in at most `d` rounds. -/
@[expose] def ProverWinsIn {n : ℕ} (φ : CNF (Fin n)) (d : ℕ) : Prop :=
  ∃ S : ProverStrategy n, S.depth ≤ d ∧ S.WinsFrom φ (fun _ => none)

/-- An Adversary strategy for the Prover–Adversary game (`DepthLift.tex:16-26`): given a
partial assignment `ρ` and a free variable `i`, chooses a bit `b : Bool`. -/
abbrev AdversaryStrategy (n : ℕ) := PartialAssign n → Fin n → Bool

/-! ### Top-Down Semantic Cutting Planes and Good Halfspaces -/

/-- A closed real halfspace `{x ∈ ℝ^n | ∑ i, w_i x_i ≥ b}` (`DepthBoundsSetup.tex:42`). -/
@[ext]
structure RealHalfspace (n : ℕ) where
  /-- The normal vector `w ∈ ℝ^n`. -/
  w : Fin n → ℝ
  /-- The threshold `b ∈ ℝ`. -/
  b : ℝ

namespace RealHalfspace

variable {n : ℕ}

/-- Membership of `x ∈ ℝ^n` in the halfspace `H`. -/
@[expose] def mem (H : RealHalfspace n) (x : Fin n → ℝ) : Prop :=
  H.b ≤ ∑ i : Fin n, H.w i * x i

theorem mem_iff (H : RealHalfspace n) (x : Fin n → ℝ) :
    H.mem x ↔ H.b ≤ ∑ i : Fin n, H.w i * x i := Iff.rfl

/-- The underlying subset of `ℝ^n`. -/
@[expose] def toSet (H : RealHalfspace n) : Set (Fin n → ℝ) :=
  {x | H.mem x}

/-- The trivial halfspace `ℝ^n` (`0·x ≥ 0`). -/
@[expose] def univ (n : ℕ) : RealHalfspace n := ⟨0, 0⟩

@[simp] theorem mem_univ (x : Fin n → ℝ) : (univ n).mem x := by
  simp [univ, mem]

/-- Halfspace associated with an integer linear inequality. -/
@[expose] def ofIneq (I : Ineq (Fin n)) : RealHalfspace n :=
  ⟨fun i => (I.coeff i : ℝ), (I.bound : ℝ)⟩

@[simp] theorem ofIneq_w (I : Ineq (Fin n)) (i : Fin n) :
    (ofIneq I).w i = (I.coeff i : ℝ) := rfl

@[simp] theorem ofIneq_b (I : Ineq (Fin n)) :
    (ofIneq I).b = (I.bound : ℝ) := rfl

@[simp] theorem mem_ofIneq (I : Ineq (Fin n)) (x : Fin n → ℝ) :
    (ofIneq I).mem x ↔ HoldsReal I x :=
  Iff.rfl

/-- A halfspace `H ⊆ ℝ^n` is good (`DepthBoundsSetup.tex:59-61`) if `(1/2)^n ∈ H`. -/
@[expose] def IsGood (H : RealHalfspace n) : Prop :=
  H.mem (fun _ => (1 / 2 : ℝ))

theorem isGood_iff (H : RealHalfspace n) : H.IsGood ↔ H.mem (fun _ => (1 / 2 : ℝ)) := Iff.rfl

/-- The midpoint vector associated with a partial assignment `ρ`: fixed coordinates take their
`{0, 1}` value and free coordinates take `1 / 2`. -/
@[expose] noncomputable def midpointVec (ρ : PartialAssign n) : Fin n → ℝ :=
  fun i => match ρ i with
    | some b => if b then 1 else 0
    | none => (1 / 2 : ℝ)

@[simp] theorem midpointVec_of_some {ρ : PartialAssign n} {i : Fin n} {b : Bool}
    (h : ρ i = some b) : midpointVec ρ i = if b then 1 else 0 := by
  simp [midpointVec, h]

@[simp] theorem midpointVec_of_none {ρ : PartialAssign n} {i : Fin n}
    (h : ρ i = none) : midpointVec ρ i = (1 / 2 : ℝ) := by
  simp [midpointVec, h]

theorem midpointVec_eq_match (ρ : PartialAssign n) (i : Fin n) :
    midpointVec ρ i = match ρ i with
      | some b => if b then 1 else 0
      | none => (1 / 2 : ℝ) := rfl

/-- Restriction of a halfspace `H` by a partial assignment `ρ` (`DepthBoundsSetup.tex:54-56`):
points `x ∈ ℝ^{free(ρ)}` whose extension by `ρ` lies in `H`. -/
@[expose] def restrictSet (H : RealHalfspace n) (ρ : PartialAssign n) :
    Set ({i : Fin n // ρ i = none} → ℝ) :=
  {x | ∃ α : Fin n → ℝ, H.mem α ∧
    (∀ i b, ρ i = some b → α i = if b then 1 else 0) ∧
    (∀ i : {i : Fin n // ρ i = none}, α i.1 = x i)}

/-- `H ↾ ρ` is good iff `H` contains `midpointVec ρ`. -/
theorem half_mem_restrictSet_iff (H : RealHalfspace n) (ρ : PartialAssign n) :
    (fun _ => (1 / 2 : ℝ)) ∈ H.restrictSet ρ ↔ H.mem (midpointVec ρ) := by
  constructor
  · rintro ⟨α, hα, hfix, hfree⟩
    have heq : α = midpointVec ρ := by
      funext i
      cases h : ρ i with
      | some b => simpa [midpointVec, h] using hfix i b h
      | none => simpa [midpointVec, h] using hfree ⟨i, h⟩
    rwa [← heq]
  · intro h
    refine ⟨midpointVec ρ, h, fun i b hi => by simp [midpointVec, hi], fun i => ?_⟩
    simp [midpointVec, i.2]

end RealHalfspace

/-- A top-down Semantic Cutting Planes (`sCP`) refutation DAG of a CNF formula `φ`
(`DepthBoundsSetup.tex:40-48`). Nodes are topologically indexed in `Fin numNodes` so that edges
strictly decrease the index (ensuring acyclicity), `root` is the unique source labeled `ℝ^n`,
and each node is either a leaf falsifying a clause of `φ` or an internal node with `≤ 2`
children covering its `{0, 1}` points. -/
structure SCPDAG {n : ℕ} (φ : CNF (Fin n)) where
  /-- Number of nodes in the DAG. -/
  numNodes : ℕ
  /-- The source node. -/
  root : Fin numNodes
  /-- Halfspace labeling each node. -/
  label : Fin numNodes → RealHalfspace n
  /-- Optional pair of children for each node (`none` means a leaf/sink). -/
  children : Fin numNodes → Option (Fin numNodes × Fin numNodes)
  /-- Acyclicity: children have strictly smaller index than their parent. -/
  acyclic : ∀ u v w, children u = some (v, w) → v < u ∧ w < u
  /-- Root condition (`DepthBoundsSetup.tex:44`): `H_root = ℝ^n`. -/
  root_univ : ∀ x : Fin n → ℝ, (label root).mem x
  /-- Internal-node condition (`DepthBoundsSetup.tex:45`): `H_u ∩ {0,1}^n ⊆ H_v ∪ H_w`. -/
  internal_sound : ∀ u v w, children u = some (v, w) →
    ∀ σ : Fin n → Bool, (label u).mem (boolVec σ) →
      (label v).mem (boolVec σ) ∨ (label w).mem (boolVec σ)
  /-- Leaf condition (`DepthBoundsSetup.tex:46`): `H_u ∩ {0,1}^n ⊆ C⁻¹(0)` for some `C ∈ φ`. -/
  leaf_sound : ∀ u, children u = none →
    ∃ c ∈ φ, ∀ σ : Fin n → Bool, (label u).mem (boolVec σ) → c.eval σ = false

namespace SCPDAG

/-- Longest path length from node `u` to a leaf in an `sCP` refutation DAG. -/
def nodeDepth {n : ℕ} {φ : CNF (Fin n)} (D : SCPDAG φ) (u : Fin D.numNodes) : ℕ :=
  match h : D.children u with
  | none => 0
  | some (v, w) =>
      have hv : v.val < u.val := (D.acyclic u v w h).1
      have hw : w.val < u.val := (D.acyclic u v w h).2
      1 + max (D.nodeDepth v) (D.nodeDepth w)
termination_by u.val

/-- Depth of an `sCP` refutation DAG: length of the longest path from the root to a leaf. -/
@[expose] def depth {n : ℕ} {φ : CNF (Fin n)} (D : SCPDAG φ) : ℕ :=
  D.nodeDepth D.root

theorem nodeDepth_leaf {n : ℕ} {φ : CNF (Fin n)} (D : SCPDAG φ) {u : Fin D.numNodes}
    (h : D.children u = none) : D.nodeDepth u = 0 := by
  unfold nodeDepth
  split <;> simp_all

theorem nodeDepth_internal {n : ℕ} {φ : CNF (Fin n)} (D : SCPDAG φ) {u v w : Fin D.numNodes}
    (h : D.children u = some (v, w)) :
    D.nodeDepth u = 1 + max (D.nodeDepth v) (D.nodeDepth w) := by
  conv_lhs => unfold nodeDepth
  split <;> simp_all

end SCPDAG

/-- `φ` has a Semantic Cutting Planes refutation of depth at most `d`. -/
@[expose] def SCPRefutableInDepth {n : ℕ} (φ : CNF (Fin n)) (d : ℕ) : Prop :=
  ∃ D : SCPDAG φ, D.depth ≤ d

/-- Bottom-up `sCP` derivability of a halfspace `H` from a set of initial halfspaces `Γ` in depth
at most `d` (`definitions.tex:40-49`, `Applications.tex:49`). -/
inductive SCPDerivesInDepth {n : ℕ} (Γ : Set (RealHalfspace n)) :
    RealHalfspace n → ℕ → Prop
  /-- An initial halfspace has depth `0`. -/
  | hyp {H : RealHalfspace n} (hH : H ∈ Γ) : SCPDerivesInDepth Γ H 0
  /-- Semantic deduction from two halfspaces of depths `d₁, d₂`. -/
  | deduct {H₁ H₂ H : RealHalfspace n} {d₁ d₂ : ℕ}
      (h₁ : SCPDerivesInDepth Γ H₁ d₁) (h₂ : SCPDerivesInDepth Γ H₂ d₂)
      (hsound : ∀ σ : Fin n → Bool,
        H₁.mem (boolVec σ) → H₂.mem (boolVec σ) → H.mem (boolVec σ)) :
      SCPDerivesInDepth Γ H (max d₁ d₂ + 1)

/-- The `r`-round Semantic Cutting Planes relaxation of a set of halfspaces `Γ`
(`Applications.tex:49`): the set of points `x ∈ ℝ^n` satisfying every halfspace derivable from
`Γ` in `sCP`-depth at most `r`. -/
@[expose] def scpRelaxation {n : ℕ} (Γ : Set (RealHalfspace n)) (r : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ H d, d ≤ r → SCPDerivesInDepth Γ H d → H.mem x}

/-! ### XOR₄ Lifting, Bipartite Boundary Expansion, and Parity CNF Encoding -/

/-- The block-wise `XOR₄^n : {0, 1}^{n × 4} → {0, 1}^n` map (`DepthLift.tex:4-6`). -/
@[expose] def xor4Map {n : ℕ} (x : Fin n × Fin 4 → Bool) : Fin n → Bool :=
  fun i => parityOn Finset.univ (fun j : Fin 4 => x (i, j))

theorem xor4Map_eq_parityOn {n : ℕ} (x : Fin n × Fin 4 → Bool) (i : Fin n) :
    xor4Map x i = parityOn Finset.univ (fun j : Fin 4 => x (i, j)) := rfl

/-- Lifting a partial assignment `ρ` on `Fin n × Fin 4` to `Fin n` (`DepthLift.tex:33-37`):
block `i` is fixed to the `XOR₄` of its four bits if all four are fixed, and free otherwise. -/
@[expose] def xor4Partial {n : ℕ} (ρ : PartialAssign (n * 4)) : PartialAssign n :=
  fun i =>
    match ρ (finProdFinEquiv (i, 0)), ρ (finProdFinEquiv (i, 1)),
          ρ (finProdFinEquiv (i, 2)), ρ (finProdFinEquiv (i, 3)) with
    | some b0, some b1, some b2, some b3 => some (b0 ^^ b1 ^^ b2 ^^ b3)
    | _, _, _, _ => none

theorem xor4Partial_eq_match {n : ℕ} (ρ : PartialAssign (n * 4)) (i : Fin n) :
    xor4Partial ρ i =
      match ρ (finProdFinEquiv (i, 0)), ρ (finProdFinEquiv (i, 1)),
            ρ (finProdFinEquiv (i, 2)), ρ (finProdFinEquiv (i, 3)) with
      | some b0, some b1, some b2, some b3 => some (b0 ^^ b1 ^^ b2 ^^ b3)
      | _, _, _, _ => none := rfl

/-- The CNF encoding of a single clause `c` composed with `XOR₄^n` (`DepthLift.tex:7`):
one clause excluding each assignment to the lifted blocks of `c` whose `XOR₄^n` image falsifies
`c`. -/
@[expose] noncomputable def xor4Clause {n : ℕ} (c : Clause (Fin n)) : CNF (Fin (n * 4)) :=
  let vars : Finset (Fin n) := (c.map Prod.fst).toFinset
  let block : Finset (Fin (n * 4)) :=
    vars.biUnion fun i => Finset.univ.image fun j : Fin 4 => finProdFinEquiv (i, j)
  let bad : Finset (Finset (Fin (n * 4))) :=
    block.powerset.filter fun A =>
      c.eval (fun i => parityOn Finset.univ fun j : Fin 4 =>
        decide (finProdFinEquiv (i, j) ∈ A)) = false
  bad.toList.map fun A => Clause.exclude block fun v => decide (v ∈ A)

theorem mem_xor4Clause_iff {n : ℕ} {c : Clause (Fin n)} {c' : Clause (Fin (n * 4))} :
    let vars : Finset (Fin n) := (c.map Prod.fst).toFinset
    let block : Finset (Fin (n * 4)) :=
      vars.biUnion fun i => Finset.univ.image fun j : Fin 4 => finProdFinEquiv (i, j)
    c' ∈ xor4Clause c ↔ ∃ A ⊆ block,
      c.eval (fun i => parityOn Finset.univ fun j : Fin 4 =>
        decide (finProdFinEquiv (i, j) ∈ A)) = false ∧
      Clause.exclude block (fun v => decide (v ∈ A)) = c' := by
  simp [xor4Clause, and_assoc]

/-- The lifted CNF formula `F ∘ XOR₄^n` (`DepthLift.tex:7`). -/
@[expose] noncomputable def xor4Lift {n : ℕ} (φ : CNF (Fin n)) : CNF (Fin (n * 4)) :=
  φ.flatMap xor4Clause

theorem mem_xor4Lift_iff {n : ℕ} {φ : CNF (Fin n)} {c' : Clause (Fin (n * 4))} :
    c' ∈ xor4Lift φ ↔ ∃ c ∈ φ, c' ∈ xor4Clause c :=
  List.mem_flatMap

/-- The constraint-variable bipartite graph `G_F` of a parity system (`DirectDepthBound.tex:5-8`):
equation `i` is adjacent to variable `j` iff `j ∈ F[i].vars`. -/
@[expose] def constraintGraph {n : ℕ} (F : ParitySystem (Fin n)) :
    Fin F.length → Fin n → Prop :=
  fun i j => j ∈ F[i].vars

theorem constraintGraph_iff {n : ℕ} (F : ParitySystem (Fin n)) (i : Fin F.length) (j : Fin n) :
    constraintGraph F i j ↔ j ∈ F[i].vars := Iff.rfl

instance {n : ℕ} (F : ParitySystem (Fin n)) (i : Fin F.length) (j : Fin n) :
    Decidable (constraintGraph F i j) :=
  inferInstanceAs (Decidable (j ∈ F[i].vars))

/-- A bipartite graph `G : ι → κ → Prop` is an `(r, s)`-boundary expander
(`DirectDepthBound.tex:10-14`) if every left subset `W` of size at most `r` has at least
`s * |W|` unique neighbors (boundary vertices). -/
@[expose] def IsBoundaryExpander {ι κ : Type*} [Fintype κ]
    (G : ι → κ → Prop) [∀ i j, Decidable (G i j)] (r : ℕ) (s : ℝ) : Prop :=
  ∀ W : Finset ι, W.card ≤ r → s * (W.card : ℝ) ≤ ((Bipartite.uniqueNeighbors G W).card : ℝ)

/-- The CNF encoding of a system of `𝔽₂`-linear equations (`DirectDepthBound.tex:4`), using
`Cslib.Logic.PL.CNF.parityOnEq` for each equation. -/
@[expose] noncomputable def paritySystemCNF {n : ℕ} (F : ParitySystem (Fin n)) : CNF (Fin n) :=
  F.flatMap fun e => CNF.parityOnEq e.vars e.rhs

theorem mem_paritySystemCNF_iff {n : ℕ} {F : ParitySystem (Fin n)} {c : Clause (Fin n)} :
    c ∈ paritySystemCNF F ↔ ∃ e ∈ F, c ∈ CNF.parityOnEq e.vars e.rhs :=
  List.mem_flatMap

theorem eval_paritySystemCNF_eq_true_iff {n : ℕ} (F : ParitySystem (Fin n))
    (σ : Fin n → Bool) :
    (paritySystemCNF F).eval σ = true ↔ F.Holds σ := by
  simp only [paritySystemCNF, CNF.eval_flatMap_eq_true_iff, CNF.eval_parityOnEq_eq_true_iff,
    ParitySystem.Holds]

/-! ### Supercritical Size-Depth Tradeoff Conjecture (`intro.tex:229-231`) -/

/-- Cutting Planes DAG depth of a derivation of `I` from `Γ` (`definitions.tex:48-49`). -/
inductive CPDerivesInDepth {n : ℕ} (Γ : Set (Ineq (Fin n))) : Ineq (Fin n) → ℕ → Prop
  /-- An initial inequality has depth `0`. -/
  | hyp {I : Ineq (Fin n)} (hI : I ∈ Γ) : CPDerivesInDepth Γ I 0
  /-- Unit-cube axiom `x_i ≥ 0`. -/
  | nonneg (i : Fin n) : CPDerivesInDepth Γ (Ineq.nonneg i) 0
  /-- Unit-cube axiom `-x_i ≥ -1`. -/
  | leOne (i : Fin n) : CPDerivesInDepth Γ (Ineq.leOne i) 0
  /-- Sum of two inequalities of depths `d₁, d₂`. -/
  | add {I J : Ineq (Fin n)} {d₁ d₂ : ℕ}
      (hI : CPDerivesInDepth Γ I d₁) (hJ : CPDerivesInDepth Γ J d₂) :
      CPDerivesInDepth Γ (I + J) (max d₁ d₂ + 1)
  /-- Positive integer scaling. -/
  | smul {I : Ineq (Fin n)} {d : ℕ} (c : ℕ) (hc : 0 < c) (hI : CPDerivesInDepth Γ I d) :
      CPDerivesInDepth Γ (c • I) (d + 1)
  /-- Rounded division. -/
  | div {I : Ineq (Fin n)} {d : ℕ} (c : ℕ) (hc : 0 < c)
      (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v) (hI : CPDerivesInDepth Γ I d) :
      CPDerivesInDepth Γ (I.div c) (d + 1)

/-- Joint size-and-depth Cutting Planes derivability: a single Cutting Planes proof of size `≤ s`
whose derivation DAG has depth `≤ d`. -/
inductive CPProofWithDepth {n : ℕ} (Γ : Set (Ineq (Fin n))) :
    List (Ineq (Fin n) × ℕ) → Prop
  /-- Empty proof. -/
  | nil : CPProofWithDepth Γ []
  /-- Hypothesis at depth `0`. -/
  | hyp {ls} {I : Ineq (Fin n)} (h : CPProofWithDepth Γ ls) (hI : I ∈ Γ) :
      CPProofWithDepth Γ ((I, 0) :: ls)
  /-- Axiom `x_i ≥ 0` at depth `0`. -/
  | nonneg {ls} (h : CPProofWithDepth Γ ls) (i : Fin n) :
      CPProofWithDepth Γ ((Ineq.nonneg i, 0) :: ls)
  /-- Axiom `-x_i ≥ -1` at depth `0`. -/
  | leOne {ls} (h : CPProofWithDepth Γ ls) (i : Fin n) :
      CPProofWithDepth Γ ((Ineq.leOne i, 0) :: ls)
  /-- Sum of two earlier lines. -/
  | add {ls} {I J : Ineq (Fin n)} {d₁ d₂ : ℕ} (h : CPProofWithDepth Γ ls)
      (hI : (I, d₁) ∈ ls) (hJ : (J, d₂) ∈ ls) :
      CPProofWithDepth Γ ((I + J, max d₁ d₂ + 1) :: ls)
  /-- Positive integer scaling of an earlier line. -/
  | smul {ls} {I : Ineq (Fin n)} {d : ℕ} (h : CPProofWithDepth Γ ls)
      (c : ℕ) (hc : 0 < c) (hI : (I, d) ∈ ls) :
      CPProofWithDepth Γ ((c • I, d + 1) :: ls)
  /-- Rounded division of an earlier line. -/
  | div {ls} {I : Ineq (Fin n)} {d : ℕ} (h : CPProofWithDepth Γ ls)
      (c : ℕ) (hc : 0 < c) (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v) (hI : (I, d) ∈ ls) :
      CPProofWithDepth Γ ((I.div c, d + 1) :: ls)

/-- **Conjecture (`conj:deepProofs`, `intro.tex:229-231`)**: There exists a family of unsatisfiable
CNF formulas `{F_n}` (with `n` variables) that admit quasipolynomial-size Cutting Planes
refutations, yet every quasipolynomial-size Cutting Planes refutation of `F_n` requires
superlinear depth `ω(n)`. -/
def DeepProofsConjecture : Prop :=
  ∃ (F : (n : ℕ) → CNF (Fin n)),
    (∀ n, 2 ≤ n → ¬ (F n).Satisfiable) ∧
    (∃ k : ℕ, ∀ n, 2 ≤ n →
      CuttingPlanes.RefutableInSize (F n).toIneqs (n ^ ((Nat.log 2 n + 1) ^ k))) ∧
    ∀ k : ℕ, ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ ls : List (Ineq (Fin n) × ℕ),
      CPProofWithDepth (F n).toIneqs ls →
      ls.length ≤ n ^ ((Nat.log 2 n + 1) ^ k) →
      ∀ d : ℕ, (Ineq.contra, d) ∈ ls → C * n < d

end Papers.arxiv_2102_05019
