module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.Basic
public import PaperLib.Combinatorics.LatticePath.BalancedPath
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2110_09394.ExclusionClusterDefs
public import Papers.arxiv_2110_09394.ExclusionTraceBridge

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chiral Triangular Lattice Walks, Operators, and Figures 2--3

Formalization of the chiral triangular lattice hopping operators, closed walks, polygon bridge,
and Figures 2--3 from Ouvry--Polychronakos, *Signed area enumeration for lattice walks*
(`arXiv:2110.09394v3`, `OuvryPolychronakos.tex:570-600`), proved under standard Lean axioms:

* **Chiral hopping operators (`OuvryPolychronakos.tex:570-600`)**: `triOpU`, `triOpV`, `triOpW`
  and their units in `QuantumTorus Q`, satisfying `V * U = Q^2 • (U * V)`, `W = Q • U⁻¹ * V⁻¹`,
  and the `g = 3` exclusion Hamiltonian identity `H = U + V + W = i(-u + u⁻¹) v + v⁻²`.
* **Chiral triangular walks, signed area, and Figures 2--3**: `TriangularWalk`,
  `ClosedTriangularWalk`, `TriStep`, linear closure `#U = #V = #W`, multinomial count
  `(3m)! / (m!)^3`, equilateral polygon embedding `toEquilateralPolygon` with
  `Polygon.signedArea = (√3 / 4) * triWalkSignedArea`, quantum torus expansion
  `triangularHopping_pow_constTerm`, and explicit witnesses for Figures 2 and 3.
-/

public section

open scoped Finset EuclideanGeometry
open Combinatorics

namespace Papers.arxiv_2110_09394

/-! ### 1. Chiral Triangular Hopping Operators `U, V, W` (`OuvryPolychronakos.tex:570-600`) -/

section TriangularOperators

variable {R : Type*} [CommRing R]

/-- Chiral hopping operator `U = -i u v` in `QuantumTorus Q`. -/
noncomputable def triOpU (Q : Rˣ) (i : R) : QuantumTorus Q :=
  (-i) • (QuantumTorus.x Q * QuantumTorus.y Q)

theorem triOpU_def (Q : Rˣ) (i : R) :
    triOpU Q i = (-i) • (QuantumTorus.x Q * QuantumTorus.y Q) := by rfl

/-- Basis expression `triOpU Q i = (-i) • basis 1 1`. -/
theorem triOpU_eq_basis (Q : Rˣ) (i : R) : triOpU Q i = (-i) • QuantumTorus.basis 1 1 := by
  rw [triOpU_def, QuantumTorus.x_mul_y]

/-- Chiral hopping operator `V = i u⁻¹ v` in `QuantumTorus Q`. -/
noncomputable def triOpV (Q : Rˣ) (i : R) : QuantumTorus Q :=
  i • (QuantumTorus.xInv Q * QuantumTorus.y Q)

theorem triOpV_def (Q : Rˣ) (i : R) :
    triOpV Q i = i • (QuantumTorus.xInv Q * QuantumTorus.y Q) := by rfl

/-- Basis expression `triOpV Q i = i • basis (-1) 1`. -/
theorem triOpV_eq_basis (Q : Rˣ) (i : R) : triOpV Q i = i • QuantumTorus.basis (-1) 1 := by
  rw [triOpV_def, QuantumTorus.xInv_def, QuantumTorus.y_def, QuantumTorus.basis_mul_basis]; simp

/-- Chiral hopping operator `W = v⁻²` in `QuantumTorus Q`. -/
noncomputable def triOpW (Q : Rˣ) : QuantumTorus Q :=
  ((QuantumTorus.yUnit Q ^ (-2 : ℤ) : (QuantumTorus Q)ˣ) : QuantumTorus Q)

theorem triOpW_def (Q : Rˣ) :
    triOpW Q = ((QuantumTorus.yUnit Q ^ (-2 : ℤ) : (QuantumTorus Q)ˣ) : QuantumTorus Q) := by rfl

/-- Basis expression `triOpW Q = basis 0 (-2)`. -/
theorem triOpW_eq_basis (Q : Rˣ) : triOpW Q = QuantumTorus.basis 0 (-2) := by
  rw [triOpW_def, QuantumTorus.val_yUnit_zpow]

/-- Unit wrapper for `triOpU Q i` when `i ^ 2 = -1`, with inverse `i • (v⁻¹ * u⁻¹)`. -/
noncomputable def triOpUUnit (Q : Rˣ) (i : R) (hi : i ^ 2 = -1) : (QuantumTorus Q)ˣ where
  val := triOpU Q i
  inv := i • (QuantumTorus.yInv Q * QuantumTorus.xInv Q)
  val_inv := by
    have h : (-i) * i = 1 := by linear_combination -hi
    rw [triOpU_def, smul_mul_smul_comm, h, one_smul, mul_assoc, ← mul_assoc (QuantumTorus.y Q),
      QuantumTorus.y_mul_yInv, one_mul, QuantumTorus.x_mul_xInv]
  inv_val := by
    have h : i * (-i) = 1 := by linear_combination -hi
    rw [triOpU_def, smul_mul_smul_comm, h, one_smul, mul_assoc,
      ← mul_assoc (QuantumTorus.xInv Q), QuantumTorus.xInv_mul_x, one_mul, QuantumTorus.yInv_mul_y]

@[simp] theorem val_triOpUUnit (Q : Rˣ) (i : R) (hi : i ^ 2 = -1) :
    (triOpUUnit Q i hi : QuantumTorus Q) = triOpU Q i := by rfl

@[simp] theorem val_inv_triOpUUnit (Q : Rˣ) (i : R) (hi : i ^ 2 = -1) :
    (((triOpUUnit Q i hi)⁻¹ : (QuantumTorus Q)ˣ) : QuantumTorus Q) =
      i • (QuantumTorus.yInv Q * QuantumTorus.xInv Q) := by rfl

/-- Unit wrapper for `triOpV Q i` when `i ^ 2 = -1`, with inverse `(-i) • (v⁻¹ * u)`. -/
noncomputable def triOpVUnit (Q : Rˣ) (i : R) (hi : i ^ 2 = -1) : (QuantumTorus Q)ˣ where
  val := triOpV Q i
  inv := (-i) • (QuantumTorus.yInv Q * QuantumTorus.x Q)
  val_inv := by
    have h : i * (-i) = 1 := by linear_combination -hi
    rw [triOpV_def, smul_mul_smul_comm, h, one_smul, mul_assoc, ← mul_assoc (QuantumTorus.y Q),
      QuantumTorus.y_mul_yInv, one_mul, QuantumTorus.xInv_mul_x]
  inv_val := by
    have h : (-i) * i = 1 := by linear_combination -hi
    rw [triOpV_def, smul_mul_smul_comm, h, one_smul, mul_assoc, ← mul_assoc (QuantumTorus.x Q),
      QuantumTorus.x_mul_xInv, one_mul, QuantumTorus.yInv_mul_y]

@[simp] theorem val_triOpVUnit (Q : Rˣ) (i : R) (hi : i ^ 2 = -1) :
    (triOpVUnit Q i hi : QuantumTorus Q) = triOpV Q i := by rfl

@[simp] theorem val_inv_triOpVUnit (Q : Rˣ) (i : R) (hi : i ^ 2 = -1) :
    (((triOpVUnit Q i hi)⁻¹ : (QuantumTorus Q)ˣ) : QuantumTorus Q) =
      (-i) • (QuantumTorus.yInv Q * QuantumTorus.x Q) := by rfl

/-- Unit wrapper `yUnit Q ^ (-2)` for `triOpW Q`. -/
noncomputable def triOpWUnit (Q : Rˣ) : (QuantumTorus Q)ˣ := QuantumTorus.yUnit Q ^ (-2 : ℤ)

@[simp] theorem val_triOpWUnit (Q : Rˣ) : (triOpWUnit Q : QuantumTorus Q) = triOpW Q := by rfl

/-- Commutation relation `V * U = Q^2 • (U * V)` (`OuvryPolychronakos.tex:572`). -/
theorem triOpV_mul_triOpU (Q : Rˣ) (i : R) :
    triOpV Q i * triOpU Q i = ((Q ^ 2 : Rˣ) : R) • (triOpU Q i * triOpV Q i) := by
  rw [triOpU_eq_basis, triOpV_eq_basis, smul_mul_smul_comm, smul_mul_smul_comm,
    QuantumTorus.basis_mul_basis, QuantumTorus.basis_mul_basis, smul_smul, smul_smul, smul_smul]
  norm_num
  congr 1
  have hQi : (Q : R) * ((Q⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc i * i * (Q : R)
      = i * i * (Q : R) * ((Q : R) * ((Q⁻¹ : Rˣ) : R)) := by rw [hQi, mul_one]
    _ = (Q : R) ^ 2 * (i * i) * ((Q⁻¹ : Rˣ) : R) := by ring

/-- Closure identity `W = Q • U⁻¹ * V⁻¹` (`OuvryPolychronakos.tex:572`). -/
theorem triOpW_eq (Q : Rˣ) (i : R) (hi : i ^ 2 = -1) :
    triOpW Q =
      (Q : R) • (((triOpUUnit Q i hi)⁻¹ : (QuantumTorus Q)ˣ) : QuantumTorus Q) *
        (((triOpVUnit Q i hi)⁻¹ : (QuantumTorus Q)ˣ) : QuantumTorus Q) := by
  rw [triOpW_eq_basis, val_inv_triOpUUnit, val_inv_triOpVUnit, QuantumTorus.yInv_def,
    QuantumTorus.xInv_def, QuantumTorus.x_def, QuantumTorus.basis_mul_basis,
    QuantumTorus.basis_mul_basis, smul_smul, smul_smul, smul_smul, smul_mul_smul_comm,
    QuantumTorus.basis_mul_basis, smul_smul]
  norm_num
  have hQi : (Q : R) * ((Q⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h1 : -((Q : R) * i * (Q : R) * (i * ((Q⁻¹ : Rˣ) : R)) * ((Q⁻¹ : Rˣ) : R)) = 1 := by
    calc -((Q : R) * i * (Q : R) * (i * ((Q⁻¹ : Rˣ) : R)) * ((Q⁻¹ : Rˣ) : R))
        = -(i ^ 2) * ((Q : R) * ((Q⁻¹ : Rˣ) : R)) * ((Q : R) * ((Q⁻¹ : Rˣ) : R)) := by ring
      _ = 1 := by rw [hi, hQi]; ring
  rw [← neg_smul, h1, one_smul]

/-- The chiral triangular lattice Hamiltonian `H = U + V + W` (`OuvryPolychronakos.tex:581`). -/
noncomputable def triangularHopping (Q : Rˣ) (i : R) : QuantumTorus Q :=
  triOpU Q i + triOpV Q i + triOpW Q

theorem triangularHopping_def (Q : Rˣ) (i : R) :
    triangularHopping Q i = triOpU Q i + triOpV Q i + triOpW Q := by rfl

/-- Reduction of the triangular hopping Hamiltonian to `g = 3` exclusion form
`H = i(-u + u⁻¹) v + v⁻²` (`OuvryPolychronakos.tex:595-600`). -/
theorem triangularHopping_eq_exclusion (Q : Rˣ) (i : R) :
    triangularHopping Q i =
      quantumExclusionHamiltonian Q 3
        (torusOfLaurent Q (i • (-LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))))
        (torusOfLaurent Q 1) := by
  rw [triangularHopping_def, triOpU_def, triOpV_def, triOpW_def, quantumExclusionHamiltonian_def,
    map_smul, map_add, map_neg, torusOfLaurent_T_one, torusOfLaurent_T_neg_one, map_one, mul_one,
    smul_mul_assoc, add_mul, neg_mul, smul_add, smul_neg, ← neg_smul,
    show (1 - ((3 : ℕ) : ℤ)) = (-2 : ℤ) by norm_num]

end TriangularOperators

/-! ### 2. Chiral Triangular Walks, Linear Closure, Polygon Bridge, and Figures 2--3 -/

section TriangularWalks

/-- The three chiral step vectors `{(1, 1), (-1, 1), (0, -2)}` corresponding to `U, V, W`. -/
def triangularStepSet : Set (Fin 2 → ℤ) := {![1, 1], ![-1, 1], ![0, -2]}

theorem triangularStepSet_def : triangularStepSet = {![1, 1], ![-1, 1], ![0, -2]} := by rfl

@[simp, grind =] theorem mem_triangularStepSet_iff {v : Fin 2 → ℤ} :
    v ∈ triangularStepSet ↔ v = ![1, 1] ∨ v = ![-1, 1] ∨ v = ![0, -2] := by
  rw [triangularStepSet_def]; rfl

/-- Chiral triangular walks of length `n` starting at the origin. -/
abbrev TriangularWalk (n : ℕ) : Type :=
  {γ : LatticeStepPath triangularStepSet n // γ.vertex 0 = 0}

/-- Closed chiral triangular walks of length `n` starting and ending at the origin. -/
abbrev ClosedTriangularWalk (n : ℕ) : Type :=
  {γ : LatticeStepPath triangularStepSet n // γ.vertex 0 = 0 ∧ γ.vertex (Fin.last n) = 0}

/-- Forget the closing condition on a `ClosedTriangularWalk n`. -/
def ClosedTriangularWalk.toTriangularWalk {n : ℕ} (γ : ClosedTriangularWalk n) :
    TriangularWalk n := ⟨γ.1, γ.2.1⟩

theorem ClosedTriangularWalk.toTriangularWalk_def {n : ℕ} (γ : ClosedTriangularWalk n) :
    γ.toTriangularWalk = ⟨γ.1, γ.2.1⟩ := by rfl

@[simp, grind =] theorem ClosedTriangularWalk.toTriangularWalk_val {n : ℕ}
    (γ : ClosedTriangularWalk n) : γ.toTriangularWalk.1 = γ.1 := by rfl

/-- The three chiral step labels `U, V, W` on the triangular lattice. -/
inductive TriStep : Type | U | V | W deriving DecidableEq

/-- Equivalence between `TriStep` and `Fin 3`. -/
def triStepEquivFinThree : TriStep ≃ Fin 3 where
  toFun | .U => 0 | .V => 1 | .W => 2
  invFun i := if i = 0 then .U else if i = 1 then .V else .W
  left_inv s := by cases s <;> decide
  right_inv i := by fin_cases i <;> decide

instance instFintypeTriStep : Fintype TriStep := Fintype.ofEquiv (Fin 3) triStepEquivFinThree.symm

/-- Map a chiral step label to its lattice step vector in `Fin 2 → ℤ`. -/
def TriStep.toVec : TriStep → (Fin 2 → ℤ)
  | .U => ![1, 1] | .V => ![-1, 1] | .W => ![0, -2]

theorem TriStep.toVec_def (s : TriStep) :
    s.toVec = match s with | .U => ![1, 1] | .V => ![-1, 1] | .W => ![0, -2] := by rfl

@[simp] theorem TriStep.toVec_U : TriStep.U.toVec = ![1, 1] := by rfl
@[simp] theorem TriStep.toVec_V : TriStep.V.toVec = ![-1, 1] := by rfl
@[simp] theorem TriStep.toVec_W : TriStep.W.toVec = ![0, -2] := by rfl

theorem TriStep.toVec_mem (s : TriStep) : s.toVec ∈ triangularStepSet := by cases s <;> simp

/-- Decode a lattice step vector in `triangularStepSet` back to `TriStep`. -/
def TriStep.ofVec (v : Fin 2 → ℤ) : TriStep :=
  if v 0 = 1 then .U else if v 0 = -1 then .V else .W

theorem TriStep.ofVec_def (v : Fin 2 → ℤ) :
    TriStep.ofVec v = if v 0 = 1 then .U else if v 0 = -1 then .V else .W := by rfl

@[simp] theorem TriStep.ofVec_toVec (s : TriStep) : TriStep.ofVec s.toVec = s := by
  cases s <;> decide

theorem TriStep.toVec_ofVec {v : Fin 2 → ℤ} (hv : v ∈ triangularStepSet) :
    (TriStep.ofVec v).toVec = v := by
  rcases mem_triangularStepSet_iff.mp hv with rfl | rfl | rfl <;> decide

private theorem filter_lt_succ_eq_insert_tri {n : ℕ} (i : Fin n) :
    Finset.univ.filter (fun j : Fin n ↦ j.val < i.succ.val) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ j.val < i.castSucc.val)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega

/-- Construct a `TriangularWalk n` from a sequence of `n` chiral step labels. -/
def triangularWalkOfFun {n : ℕ} (f : Fin n → TriStep) : TriangularWalk n :=
  ⟨⟨fun t ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t.val), (f j).toVec,
    fun i ↦ by
      rw [filter_lt_succ_eq_insert_tri i, Finset.sum_insert (by simp), add_sub_cancel_right]
      exact (f i).toVec_mem⟩, by simp⟩

theorem triangularWalkOfFun_vertex {n : ℕ} (f : Fin n → TriStep) (t : Fin (n + 1)) :
    (triangularWalkOfFun f).1.vertex t =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t.val), (f j).toVec := by rfl

@[simp, grind =] theorem triangularWalkOfFun_stepVec {n : ℕ} (f : Fin n → TriStep) (i : Fin n) :
    (triangularWalkOfFun f).1.stepVec i = (f i).toVec := by
  rw [LatticeStepPath.stepVec_def, triangularWalkOfFun_vertex, triangularWalkOfFun_vertex,
    filter_lt_succ_eq_insert_tri i, Finset.sum_insert (by simp), add_sub_cancel_right]

/-- Equivalence between length-`n` chiral triangular walks from the origin and `Fin n → TriStep`. -/
def triangularWalkEquivFun (n : ℕ) : TriangularWalk n ≃ (Fin n → TriStep) where
  toFun γ i := TriStep.ofVec (γ.1.stepVec i)
  invFun := triangularWalkOfFun
  left_inv γ := by
    apply Subtype.ext; apply LatticeStepPath.ext_start_stepVec
    · exact (triangularWalkOfFun _).2.trans γ.2.symm
    · intro i; rw [triangularWalkOfFun_stepVec]; exact TriStep.toVec_ofVec (γ.1.stepVec_mem i)
  right_inv f := by funext i; simp

@[simp, grind =] theorem triangularWalkEquivFun_apply {n : ℕ} (γ : TriangularWalk n) (i : Fin n) :
    triangularWalkEquivFun n γ i = TriStep.ofVec (γ.1.stepVec i) := by rfl

@[simp, grind =] theorem triangularWalkEquivFun_symm_apply {n : ℕ} (f : Fin n → TriStep) :
    (triangularWalkEquivFun n).symm f = triangularWalkOfFun f := by rfl

instance instFintypeTriangularWalk (n : ℕ) : Fintype (TriangularWalk n) :=
  Fintype.ofEquiv (Fin n → TriStep) (triangularWalkEquivFun n).symm

instance instFintypeClosedTriangularWalk (n : ℕ) : Fintype (ClosedTriangularWalk n) :=
  Fintype.ofEquiv {γ : TriangularWalk n // γ.1.vertex (Fin.last n) = 0}
    { toFun := fun γ ↦ ⟨γ.1.1, γ.1.2, γ.2⟩, invFun := fun γ ↦ ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Vertex `t` of a `TriangularWalk n` is the sum of its first `t` step vectors. -/
theorem triangularWalk_vertex_eq_sum {n : ℕ} (γ : TriangularWalk n) (t : Fin (n + 1)) :
    γ.1.vertex t =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t.val), γ.1.stepVec j := by
  have h := congrArg (fun w : TriangularWalk n ↦ w.1.vertex t)
    ((triangularWalkEquivFun n).symm_apply_apply γ)
  rw [triangularWalkEquivFun_symm_apply, triangularWalkOfFun_vertex] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ ↦ TriStep.toVec_ofVec (γ.1.stepVec_mem j)

/-- Endpoint of a `TriangularWalk n` is the sum of all its step vectors. -/
theorem triangularWalk_last_eq_sum {n : ℕ} (γ : TriangularWalk n) :
    γ.1.vertex (Fin.last n) = ∑ j : Fin n, γ.1.stepVec j := by
  rw [triangularWalk_vertex_eq_sum]; congr 1; ext j; simp

private theorem triStep_counts_sum {n : ℕ} (f : Fin n → TriStep) :
    #{i : Fin n | f i = .U} + #{i : Fin n | f i = .V} + #{i : Fin n | f i = .W} = n := by
  have h1 : ∀ i : Fin n, (if f i = .U then (1 : ℕ) else 0) + (if f i = .V then 1 else 0) +
      (if f i = .W then 1 else 0) = 1 := fun i ↦ by cases f i <;> decide
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ h1 i
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  exact hsum

private theorem triWalk_last_coords {n : ℕ} (f : Fin n → TriStep) :
    (triangularWalkOfFun f).1.vertex (Fin.last n) 0 =
        (#{i : Fin n | f i = .U} : ℤ) - (#{i : Fin n | f i = .V} : ℤ) ∧
      (triangularWalkOfFun f).1.vertex (Fin.last n) 1 =
        (#{i : Fin n | f i = .U} : ℤ) + (#{i : Fin n | f i = .V} : ℤ) -
          2 * (#{i : Fin n | f i = .W} : ℤ) := by
  have hlast : (triangularWalkOfFun f).1.vertex (Fin.last n) = ∑ i : Fin n, (f i).toVec := by
    rw [triangularWalk_last_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ triangularWalkOfFun_stepVec f i
  constructor
  · rw [hlast, Finset.sum_apply]
    have h0 : ∀ i : Fin n, (f i).toVec 0 =
        (if f i = .U then (1 : ℤ) else 0) - (if f i = .V then 1 else 0) :=
      fun i ↦ by cases f i <;> decide
    simp_rw [h0, Finset.sum_sub_distrib, Finset.sum_boole]
  · rw [hlast, Finset.sum_apply]
    have h1 : ∀ i : Fin n, (f i).toVec 1 = (if f i = .U then (1 : ℤ) else 0) +
        (if f i = .V then 1 else 0) - 2 * (if f i = .W then 1 else 0) :=
      fun i ↦ by cases f i <;> decide
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]

/-- Linear closure characterization: a length-`n` chiral triangular walk is closed iff its step
counts satisfy `#U = #V = #W`. -/
theorem closedTriangularWalk_counts_iff {n : ℕ} (γ : TriangularWalk n) :
    γ.1.vertex (Fin.last n) = 0 ↔
      #{i : Fin n | triangularWalkEquivFun n γ i = .U} =
          #{i : Fin n | triangularWalkEquivFun n γ i = .V} ∧
        #{i : Fin n | triangularWalkEquivFun n γ i = .V} =
          #{i : Fin n | triangularWalkEquivFun n γ i = .W} := by
  set f := triangularWalkEquivFun n γ
  have hγ : triangularWalkOfFun f = γ := by
    rw [← triangularWalkEquivFun_symm_apply]; exact (triangularWalkEquivFun n).symm_apply_apply γ
  rw [← hγ]
  obtain ⟨hx, hy⟩ := triWalk_last_coords f
  have hvec : (triangularWalkOfFun f).1.vertex (Fin.last n) = 0 ↔
      (triangularWalkOfFun f).1.vertex (Fin.last n) 0 = 0 ∧
        (triangularWalkOfFun f).1.vertex (Fin.last n) 1 = 0 :=
    ⟨fun h ↦ by simp [h], fun ⟨h0, h1⟩ ↦ by ext a; fin_cases a <;> simp [h0, h1]⟩
  rw [hvec, hx, hy]; omega

/-- No closed chiral triangular walks exist when `3` does not divide `n`. -/
theorem card_closedTriangularWalk_of_not_dvd {n : ℕ} (hnd : ¬ 3 ∣ n) :
    Fintype.card (ClosedTriangularWalk n) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun γ ↦ ?_⟩
  have hbal := (closedTriangularWalk_counts_iff γ.toTriangularWalk).mp γ.2.2
  have hsum := triStep_counts_sum (triangularWalkEquivFun n γ.toTriangularWalk)
  exact hnd ⟨#{i : Fin n | triangularWalkEquivFun n γ.toTriangularWalk i = .U}, by omega⟩

private def closedTriEquivSigma (m : ℕ) :
    ClosedTriangularWalk (3 * m) ≃
      Σ (sU : {s : Finset (Fin (3 * m)) // s.card = m}),
        {sV : Finset (Fin (3 * m)) // sV.card = m ∧ Disjoint sU.1 sV} where
  toFun γ :=
    have hbal := (closedTriangularWalk_counts_iff γ.toTriangularWalk).mp γ.2.2
    have hsum := triStep_counts_sum (triangularWalkEquivFun (3 * m) γ.toTriangularWalk)
    have hdisj : Disjoint (Finset.univ.filter fun i ↦
          triangularWalkEquivFun (3 * m) γ.toTriangularWalk i = .U)
        (Finset.univ.filter fun i ↦
          triangularWalkEquivFun (3 * m) γ.toTriangularWalk i = .V) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact absurd (h1.symm.trans h2) (by decide)
    ⟨⟨Finset.univ.filter fun i ↦ triangularWalkEquivFun (3 * m) γ.toTriangularWalk i = .U,
        by omega⟩,
     ⟨Finset.univ.filter fun i ↦ triangularWalkEquivFun (3 * m) γ.toTriangularWalk i = .V,
        by omega, hdisj⟩⟩
  invFun p :=
    let f : Fin (3 * m) → TriStep := fun i ↦
      if i ∈ p.1.1 then .U else if i ∈ p.2.1 then .V else .W
    ⟨(triangularWalkOfFun f).1, (triangularWalkOfFun f).2, by
      rw [closedTriangularWalk_counts_iff]
      simp only [triangularWalkEquivFun_apply, triangularWalkOfFun_stepVec, TriStep.ofVec_toVec]
      have hU : (Finset.univ.filter fun i : Fin (3 * m) ↦ f i = .U) = p.1.1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        split_ifs with h1 h2 <;> simp [h1]
      have hV : (Finset.univ.filter fun i : Fin (3 * m) ↦ f i = .V) = p.2.1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        by_cases h1 : i ∈ p.1.1
        · exact by simp [h1, Finset.disjoint_left.mp p.2.2.2 h1]
        · split_ifs with h2 <;> simp [h2]
      have hUc : #{i : Fin (3 * m) | f i = .U} = m := by rw [hU, p.1.2]
      have hVc : #{i : Fin (3 * m) | f i = .V} = m := by rw [hV, p.2.2.1]
      have hsum := triStep_counts_sum f
      omega⟩
  left_inv γ := by
    apply Subtype.ext
    set f := triangularWalkEquivFun (3 * m) γ.toTriangularWalk
    have hfun : (fun i : Fin (3 * m) ↦
        if i ∈ Finset.univ.filter (fun j ↦ f j = .U) then TriStep.U
        else if i ∈ Finset.univ.filter (fun j ↦ f j = .V) then .V else .W) = f := by
      funext i; cases hfi : f i <;> simp [hfi]
    have hγ : triangularWalkOfFun f = γ.toTriangularWalk := by
      rw [← triangularWalkEquivFun_symm_apply]
      exact (triangularWalkEquivFun (3 * m)).symm_apply_apply γ.toTriangularWalk
    dsimp only; rw [hfun]; exact congrArg (fun w : TriangularWalk (3 * m) ↦ w.1) hγ
  right_inv p := by
    rcases p with ⟨⟨sU, hsU⟩, ⟨sV, hsV, hdisj⟩⟩
    have hU : (Finset.univ.filter fun i : Fin (3 * m) ↦
        (if i ∈ sU then TriStep.U else if i ∈ sV then .V else .W) = .U) = sU := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h1 h2 <;> simp [h1]
    have hV : (Finset.univ.filter fun i : Fin (3 * m) ↦
        (if i ∈ sU then TriStep.U else if i ∈ sV then .V else .W) = .V) = sV := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : i ∈ sU
      · exact by simp [h1, Finset.disjoint_left.mp hdisj h1]
      · split_ifs with h2 <;> simp [h2]
    refine Sigma.ext ?_ ?_
    · apply Subtype.ext
      simpa only [triangularWalkEquivFun_apply, ClosedTriangularWalk.toTriangularWalk_val,
        triangularWalkOfFun_stepVec, TriStep.ofVec_toVec] using hU
    · refine (Subtype.heq_iff_coe_eq fun s ↦ ?_).mpr ?_
      · simp only [triangularWalkEquivFun_apply, ClosedTriangularWalk.toTriangularWalk_val,
          triangularWalkOfFun_stepVec, TriStep.ofVec_toVec, hU]
      · simpa only [triangularWalkEquivFun_apply, ClosedTriangularWalk.toTriangularWalk_val,
          triangularWalkOfFun_stepVec, TriStep.ofVec_toVec] using hV

/-- The number of closed chiral triangular walks of length `3 * m` is the trinomial coefficient
`(3 * m)! / (m!)^3`. -/
theorem card_closedTriangularWalk_mul_three (m : ℕ) :
    Fintype.card (ClosedTriangularWalk (3 * m)) = (3 * m).factorial / m.factorial ^ 3 := by
  have hcard : Fintype.card (ClosedTriangularWalk (3 * m)) =
      (3 * m).choose m * (2 * m).choose m := by
    rw [Fintype.card_congr (closedTriEquivSigma m), Fintype.card_sigma]
    have hinner : ∀ sU : {s : Finset (Fin (3 * m)) // s.card = m},
        Fintype.card {sV : Finset (Fin (3 * m)) // sV.card = m ∧ Disjoint sU.1 sV} =
          (2 * m).choose m := by
      intro sU; rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun sV : Finset (Fin (3 * m)) ↦
          sV.card = m ∧ Disjoint sU.1 sV) = Finset.powersetCard m (sU.1ᶜ) := by
        ext sV; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_compl_iff_disjoint_left, and_comm]
      rw [hfilt, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, sU.2,
        show 3 * m - m = 2 * m by omega]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1; rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun s : Finset (Fin (3 * m)) ↦ s.card = m) =
        Finset.powersetCard m Finset.univ := by ext s; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  refine Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt (pow_pos (Nat.factorial_pos m) 3)) ?_
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  rw [show 3 * m - m = 2 * m by omega] at h1; rw [show 2 * m - m = m by omega] at h2
  calc (3 * m).choose m * (2 * m).choose m * m.factorial ^ 3
      = (3 * m).choose m * m.factorial * ((2 * m).choose m * m.factorial * m.factorial) := by ring
    _ = (3 * m).choose m * m.factorial * (2 * m).factorial := by rw [h2]
    _ = (3 * m).factorial := h1

/-- Discrete signed algebraic area `∑ x_i Δy_i` of a chiral triangular walk. -/
def triWalkSignedArea {n : ℕ} (γ : TriangularWalk n) : ℤ :=
  ∑ i : Fin n, γ.1.vertex i.castSucc 0 * γ.1.stepVec i 1

theorem triWalkSignedArea_def {n : ℕ} (γ : TriangularWalk n) :
    triWalkSignedArea γ = ∑ i : Fin n, γ.1.vertex i.castSucc 0 * γ.1.stepVec i 1 := by rfl

/-- For every closed chiral triangular walk of length `n`, its signed area lies in `[-n^2, n^2]`. -/
theorem triWalkSignedArea_mem_Icc {n : ℕ} (γ : ClosedTriangularWalk n) :
    triWalkSignedArea γ.toTriangularWalk ∈ Finset.Icc (-((n : ℤ) ^ 2)) ((n : ℤ) ^ 2) := by
  have hbal := (closedTriangularWalk_counts_iff γ.toTriangularWalk).mp γ.2.2
  have hsum := triStep_counts_sum (triangularWalkEquivFun n γ.toTriangularWalk)
  set f := triangularWalkEquivFun n γ.toTriangularWalk
  set m := #{i : Fin n | f i = .U}
  have h3m : 3 * m = n := by omega
  have hx_bound : ∀ t : Fin (n + 1), -(m : ℤ) ≤ γ.1.vertex t 0 ∧ γ.1.vertex t 0 ≤ m := by
    intro t
    have hv := congrFun (triangularWalk_vertex_eq_sum γ.toTriangularWalk t) 0
    simp only [ClosedTriangularWalk.toTriangularWalk_val, Finset.sum_apply] at hv
    have hstep : ∀ j : Fin n, γ.1.stepVec j 0 =
        (if f j = .U then (1 : ℤ) else 0) - (if f j = .V then 1 else 0) := fun j ↦ by
      have hfj : f j = TriStep.ofVec (γ.1.stepVec j) := rfl
      rw [← TriStep.toVec_ofVec (γ.1.stepVec_mem j), ← hfj]
      cases f j <;> simp [TriStep.toVec_U, TriStep.toVec_V, TriStep.toVec_W]
    rw [hv]; simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_boole]
    have hleU : (#{x ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t.val) | f x = .U}) ≤ m :=
      Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
    have hleV : (#{x ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t.val) | f x = .V}) ≤ m := by
      have hcard : #{x : Fin n | f x = .V} = m := hbal.1.symm
      rw [← hcard]; exact Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
    omega
  rw [Finset.mem_Icc, triWalkSignedArea_def, ClosedTriangularWalk.toTriangularWalk_val]
  have hterm : ∀ i : Fin n, -(2 * (m : ℤ)) ≤ γ.1.vertex i.castSucc 0 * γ.1.stepVec i 1 ∧
      γ.1.vertex i.castSucc 0 * γ.1.stepVec i 1 ≤ 2 * (m : ℤ) := fun i ↦ by
    obtain ⟨hlo, hhi⟩ := hx_bound i.castSucc
    rcases mem_triangularStepSet_iff.mp (γ.1.stepVec_mem i) with hs | hs | hs <;>
      (rw [hs]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega)
  have h2mn : (n : ℤ) * (2 * (m : ℤ)) ≤ (n : ℤ) ^ 2 := by
    have hle : 2 * (m : ℤ) ≤ (n : ℤ) := by omega
    nlinarith
  constructor
  · calc (-((n : ℤ) ^ 2)) ≤ -((n : ℤ) * (2 * (m : ℤ))) := by linarith
      _ = ∑ _i : Fin n, (-(2 * (m : ℤ))) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (hterm i).1
  · calc _ ≤ ∑ _i : Fin n, (2 * (m : ℤ)) := Finset.sum_le_sum fun i _ ↦ (hterm i).2
      _ = (n : ℤ) * (2 * (m : ℤ)) := by simp
      _ ≤ (n : ℤ) ^ 2 := h2mn

/-- Number of closed chiral triangular walks of length `n` with signed area `A`. -/
def triangularAreaCount (n : ℕ) (A : ℤ) : ℕ :=
  #{γ : ClosedTriangularWalk n | triWalkSignedArea γ.toTriangularWalk = A}

theorem triangularAreaCount_def (n : ℕ) (A : ℤ) :
    triangularAreaCount n A =
      #{γ : ClosedTriangularWalk n | triWalkSignedArea γ.toTriangularWalk = A} := by rfl

theorem triangularAreaCount_eq_zero_of_not_mem_Icc {n : ℕ} {A : ℤ}
    (hA : A ∉ Finset.Icc (-((n : ℤ) ^ 2)) ((n : ℤ) ^ 2)) :
    triangularAreaCount n A = 0 := by
  rw [triangularAreaCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun γ _ heq ↦ hA (heq ▸ triWalkSignedArea_mem_Icc γ)

/-- Summing `triangularAreaCount n A` over `[-n^2, n^2]` recovers all closed triangular walks. -/
theorem sum_triangularAreaCount (n : ℕ) :
    ∑ A ∈ Finset.Icc (-((n : ℤ) ^ 2)) ((n : ℤ) ^ 2), triangularAreaCount n A =
      Fintype.card (ClosedTriangularWalk n) := by
  classical
  simp_rw [triangularAreaCount_def]
  rw [← Finset.card_biUnion]
  · congr 1; ext γ
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨triWalkSignedArea γ.toTriangularWalk, triWalkSignedArea_mem_Icc γ, rfl⟩
  · intro A _ B _ hAB; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro γ hA hB; exact hAB ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)

/-- Summing `triangularAreaCount (3 * m) A` over admissible areas gives `(3 * m)! / (m!)^3`. -/
theorem sum_triangularAreaCount_mul_three (m : ℕ) :
    ∑ A ∈ Finset.Icc (-(((3 * m : ℕ) : ℤ) ^ 2)) (((3 * m : ℕ) : ℤ) ^ 2),
      triangularAreaCount (3 * m) A = (3 * m).factorial / m.factorial ^ 3 := by
  rw [sum_triangularAreaCount, card_closedTriangularWalk_mul_three]

/-- Embed a `ClosedTriangularWalk n` as a unit-edge equilateral `Polygon` in `ℝ²` via
`(x, y) ↦ ((3/4) x + (1/4) y, (-√3/4) x + (√3/4) y)`, sending
`U ↦ (1, 0)`, `V ↦ (-1/2, √3/2)`, `W ↦ (-1/2, -√3/2)`. -/
noncomputable def ClosedTriangularWalk.toEquilateralPolygon {n : ℕ}
    (γ : ClosedTriangularWalk n) : Polygon (EuclideanSpace ℝ (Fin 2)) n :=
  ⟨fun i ↦ WithLp.toLp 2
    ![(3 / 4 : ℝ) * (γ.1.vertex i.castSucc 0 : ℝ) + (1 / 4 : ℝ) * (γ.1.vertex i.castSucc 1 : ℝ),
      (-Real.sqrt 3 / 4) * (γ.1.vertex i.castSucc 0 : ℝ) +
        (Real.sqrt 3 / 4) * (γ.1.vertex i.castSucc 1 : ℝ)]⟩

theorem ClosedTriangularWalk.toEquilateralPolygon_def {n : ℕ} (γ : ClosedTriangularWalk n) :
    γ.toEquilateralPolygon =
      ⟨fun i ↦ WithLp.toLp 2
        ![(3 / 4 : ℝ) * (γ.1.vertex i.castSucc 0 : ℝ) +
            (1 / 4 : ℝ) * (γ.1.vertex i.castSucc 1 : ℝ),
          (-Real.sqrt 3 / 4) * (γ.1.vertex i.castSucc 0 : ℝ) +
            (Real.sqrt 3 / 4) * (γ.1.vertex i.castSucc 1 : ℝ)]⟩ := by rfl

@[simp] theorem ClosedTriangularWalk.toEquilateralPolygon_apply_zero {n : ℕ}
    (γ : ClosedTriangularWalk n) (i : Fin n) :
    γ.toEquilateralPolygon i 0 =
      (3 / 4 : ℝ) * (γ.1.vertex i.castSucc 0 : ℝ) +
        (1 / 4 : ℝ) * (γ.1.vertex i.castSucc 1 : ℝ) := by rfl

@[simp] theorem ClosedTriangularWalk.toEquilateralPolygon_apply_one {n : ℕ}
    (γ : ClosedTriangularWalk n) (i : Fin n) :
    γ.toEquilateralPolygon i 1 =
      (-Real.sqrt 3 / 4) * (γ.1.vertex i.castSucc 0 : ℝ) +
        (Real.sqrt 3 / 4) * (γ.1.vertex i.castSucc 1 : ℝ) := by rfl

private noncomputable def equilateralMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![(3 / 4 : ℝ), 1 / 4], ![-Real.sqrt 3 / 4, Real.sqrt 3 / 4]]

private noncomputable def equilateralLinearMap :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis equilateralMatrix

private theorem det_equilateralLinearMap :
    LinearMap.det equilateralLinearMap = Real.sqrt 3 / 4 := by
  rw [equilateralLinearMap, LinearMap.det_toLin]
  change (Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![-Real.sqrt 3 / 4, Real.sqrt 3 / 4]]).det = _
  simp [Matrix.det_fin_two]; ring

private theorem equilateralLinearMap_apply (v : EuclideanSpace ℝ (Fin 2)) :
    equilateralLinearMap v =
      WithLp.toLp 2 ![(3 / 4 : ℝ) * v 0 + (1 / 4 : ℝ) * v 1,
        (-Real.sqrt 3 / 4) * v 0 + (Real.sqrt 3 / 4) * v 1] := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hv : v = v 0 • b 0 + v 1 • b 1 := by ext a; fin_cases a <;> simp [b]
  have hb0 : equilateralLinearMap (b 0) = WithLp.toLp 2 ![(3 / 4 : ℝ), -Real.sqrt 3 / 4] := by
    rw [equilateralLinearMap, Matrix.toLin_self]
    ext a; fin_cases a <;> simp [equilateralMatrix, Fin.sum_univ_two]
  have hb1 : equilateralLinearMap (b 1) = WithLp.toLp 2 ![(1 / 4 : ℝ), Real.sqrt 3 / 4] := by
    rw [equilateralLinearMap, Matrix.toLin_self]
    ext a; fin_cases a <;> simp [equilateralMatrix, Fin.sum_univ_two]
  conv_lhs => rw [hv, map_add, map_smul, map_smul, hb0, hb1]
  ext a; fin_cases a <;> simp <;> ring

private noncomputable def rawTriPolygon {n : ℕ} (γ : ClosedTriangularWalk n) :
    Polygon (EuclideanSpace ℝ (Fin 2)) n :=
  ⟨fun i ↦ WithLp.toLp 2 (fun a : Fin 2 ↦ (γ.1.vertex i.castSucc a : ℝ))⟩

private theorem signedArea_rawTriPolygon {n : ℕ} (γ : ClosedTriangularWalk n) :
    (rawTriPolygon γ).signedArea EuclideanGeometry.stdPlaneOrientation =
      (triWalkSignedArea γ.toTriangularWalk : ℝ) := by
  rw [Polygon.signedArea_stdPlaneOrientation_eq_trapezoid, triWalkSignedArea_def,
    ClosedTriangularWalk.toTriangularWalk_val, Int.cast_sum]
  have hrot : ∀ i : Fin n, ∀ a : Fin 2,
      rawTriPolygon γ (finRotate n i) a = (γ.1.vertex i.succ a : ℝ) := by
    intro i a; cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      by_cases hi : i = Fin.last m
      · subst hi; rw [finRotate_last, Fin.succ_last]
        change (γ.1.vertex (0 : Fin (m + 1)).castSucc a : ℝ) = (γ.1.vertex (Fin.last (m + 1)) a : ℝ)
        rw [show (0 : Fin (m + 1)).castSucc = 0 from Fin.ext rfl, γ.2.1, γ.2.2]
      · rw [finRotate_of_lt
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦ hi (Fin.ext h))]; rfl
  have hterm : ∀ i : Fin n, (rawTriPolygon γ i 0 + rawTriPolygon γ (finRotate n i) 0) *
        (rawTriPolygon γ (finRotate n i) 1 - rawTriPolygon γ i 1) =
      2 * ((γ.1.vertex i.castSucc 0 * γ.1.stepVec i 1 : ℤ) : ℝ) +
        ((γ.1.stepVec i 0 * γ.1.stepVec i 1 : ℤ) : ℝ) := by
    intro i; rw [hrot i 0, hrot i 1]
    change ((γ.1.vertex i.castSucc 0 : ℝ) + (γ.1.vertex i.succ 0 : ℝ)) *
        ((γ.1.vertex i.succ 1 : ℝ) - (γ.1.vertex i.castSucc 1 : ℝ)) = _
    have hv0 := congrFun (γ.1.vertex_succ_eq_add_stepVec i) 0
    have hv1 := congrFun (γ.1.vertex_succ_eq_add_stepVec i) 1
    simp only [Pi.add_apply] at hv0 hv1; rw [hv0, hv1]; push_cast; ring
  have hdxdy : ∑ i : Fin n, (γ.1.stepVec i 0 * γ.1.stepVec i 1 : ℤ) = 0 := by
    have hbal := (closedTriangularWalk_counts_iff γ.toTriangularWalk).mp γ.2.2
    set f := triangularWalkEquivFun n γ.toTriangularWalk
    have hstep : ∀ i : Fin n, γ.1.stepVec i 0 * γ.1.stepVec i 1 =
        (if f i = .U then (1 : ℤ) else 0) - (if f i = .V then 1 else 0) := fun i ↦ by
      have hfi : f i = TriStep.ofVec (γ.1.stepVec i) := rfl
      rw [← TriStep.toVec_ofVec (γ.1.stepVec_mem i), ← hfi]
      cases f i <;> simp [TriStep.toVec_U, TriStep.toVec_V, TriStep.toVec_W]
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_boole]; omega
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Int.cast_sum, hdxdy, Int.cast_zero,
    add_zero]; ring

/-- Compatibility with canonical `Polygon.signedArea`: the Euclidean signed area of the equilateral
polygon of a closed chiral triangular walk equals `(√3 / 4) * triWalkSignedArea`. -/
theorem signedArea_toEquilateralPolygon {n : ℕ} (γ : ClosedTriangularWalk n) :
    γ.toEquilateralPolygon.signedArea EuclideanGeometry.stdPlaneOrientation =
      (Real.sqrt 3 / 4) * (triWalkSignedArea γ.toTriangularWalk : ℝ) := by
  have hmap : γ.toEquilateralPolygon =
      (rawTriPolygon γ).map equilateralLinearMap.toAffineMap := by
    cases h1 : γ.toEquilateralPolygon
    cases h2 : (rawTriPolygon γ).map equilateralLinearMap.toAffineMap
    refine congrArg Polygon.mk (funext fun i ↦ ?_); ext a
    have h1i := congrArg (fun p : Polygon (EuclideanSpace ℝ (Fin 2)) n ↦ p i a) h1.symm
    have h2i := congrArg (fun p : Polygon (EuclideanSpace ℝ (Fin 2)) n ↦ p i a) h2.symm
    rw [h1i, h2i, Polygon.map_apply, LinearMap.coe_toAffineMap, equilateralLinearMap_apply]
    fin_cases a <;> rfl
  rw [hmap, Polygon.signedArea_map_affineMap, LinearMap.toAffineMap_linear,
    det_equilateralLinearMap, signedArea_rawTriPolygon]

/-! #### Quantum Torus Expansion of `(U + V + W)^n` and Figures 2--3 -/

section TriangularExpansion

variable {R : Type*} [CommRing R]

private def triStepScalar (i : R) : TriStep → R | .U => -i | .V => i | .W => 1

private theorem triangularHopping_eq_sum_triStep (Q : Rˣ) (i : R) :
    triangularHopping Q i =
      ∑ s : TriStep, triStepScalar i s • QuantumTorus.basis (s.toVec 0) (s.toVec 1) := by
  rw [Fintype.sum_equiv triStepEquivFinThree _
    (fun k : Fin 3 ↦ triStepScalar i (triStepEquivFinThree.symm k) •
      QuantumTorus.basis ((triStepEquivFinThree.symm k).toVec 0)
        ((triStepEquivFinThree.symm k).toVec 1)) (fun s ↦ by simp), Fin.sum_univ_three]
  change triangularHopping Q i =
    triStepScalar i .U • QuantumTorus.basis (TriStep.U.toVec 0) (TriStep.U.toVec 1) +
      triStepScalar i .V • QuantumTorus.basis (TriStep.V.toVec 0) (TriStep.V.toVec 1) +
      triStepScalar i .W • QuantumTorus.basis (TriStep.W.toVec 0) (TriStep.W.toVec 1)
  rw [triangularHopping_def, triOpU_eq_basis, triOpV_eq_basis, triOpW_eq_basis]
  simp [triStepScalar]

private def appendTriFunEquiv (n : ℕ) :
    TriStep × (Fin n → TriStep) ≃ (Fin (n + 1) → TriStep) where
  toFun p j := Fin.lastCases p.1 p.2 j
  invFun f := (f (Fin.last n), fun j ↦ f j.castSucc)
  left_inv := fun ⟨s, f⟩ ↦ Prod.ext (by simp) (by funext j; simp)
  right_inv f := by funext j; refine Fin.lastCases ?_ ?_ j <;> simp

private def appendTriStepEquiv (n : ℕ) :
    TriStep × TriangularWalk n ≃ TriangularWalk (n + 1) :=
  ((Equiv.prodCongr (Equiv.refl _) (triangularWalkEquivFun n)).trans (appendTriFunEquiv n)).trans
    (triangularWalkEquivFun (n + 1)).symm

private theorem appendTriStepEquiv_step_castSucc {n : ℕ} (s : TriStep) (γ : TriangularWalk n)
    (j : Fin n) : (appendTriStepEquiv n (s, γ)).1.stepVec j.castSucc = γ.1.stepVec j := by
  simp [appendTriStepEquiv, appendTriFunEquiv, TriStep.toVec_ofVec (γ.1.stepVec_mem j)]

private theorem appendTriStepEquiv_step_last {n : ℕ} (s : TriStep) (γ : TriangularWalk n) :
    (appendTriStepEquiv n (s, γ)).1.stepVec (Fin.last n) = s.toVec := by
  simp [appendTriStepEquiv, appendTriFunEquiv]

private theorem appendTriStepEquiv_last_vertex {n : ℕ} (s : TriStep) (γ : TriangularWalk n) :
    (appendTriStepEquiv n (s, γ)).1.vertex (Fin.last (n + 1)) =
      γ.1.vertex (Fin.last n) + s.toVec := by
  rw [triangularWalk_last_eq_sum, triangularWalk_last_eq_sum, Fin.sum_univ_castSucc]
  simp_rw [appendTriStepEquiv_step_castSucc, appendTriStepEquiv_step_last]

private theorem appendTriStepEquiv_vertex_castSucc {n : ℕ} (s : TriStep) (γ : TriangularWalk n)
    (t : Fin (n + 1)) : (appendTriStepEquiv n (s, γ)).1.vertex t.castSucc = γ.1.vertex t := by
  rw [triangularWalk_vertex_eq_sum, triangularWalk_vertex_eq_sum]; symm
  refine Finset.sum_bij (fun j _ ↦ j.castSucc)
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, lt_of_lt_of_le hj (Nat.le_of_lt_succ t.isLt)⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj, rfl⟩)
    (fun j _ ↦ (appendTriStepEquiv_step_castSucc s γ j).symm)

private theorem appendTriStepEquiv_signedArea {n : ℕ} (s : TriStep) (γ : TriangularWalk n) :
    triWalkSignedArea (appendTriStepEquiv n (s, γ)) =
      triWalkSignedArea γ + γ.1.vertex (Fin.last n) 0 * s.toVec 1 := by
  rw [triWalkSignedArea_def, triWalkSignedArea_def, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [congrFun (appendTriStepEquiv_vertex_castSucc s γ j.castSucc) 0,
      appendTriStepEquiv_step_castSucc]
  · rw [congrFun (appendTriStepEquiv_vertex_castSucc s γ (Fin.last n)) 0,
      appendTriStepEquiv_step_last]

private theorem appendTriStepEquiv_phase (i : R) {n : ℕ} (s : TriStep) (γ : TriangularWalk n) :
    ((-i) ^ #{j : Fin (n + 1) | triangularWalkEquivFun (n + 1) (appendTriStepEquiv n (s, γ)) j =
          .U} *
        i ^ #{j : Fin (n + 1) | triangularWalkEquivFun (n + 1) (appendTriStepEquiv n (s, γ)) j =
          .V}) =
      triStepScalar i s *
        ((-i) ^ #{j : Fin n | triangularWalkEquivFun n γ j = .U} *
          i ^ #{j : Fin n | triangularWalkEquivFun n γ j = .V}) := by
  have hcnt : ∀ t : TriStep,
      #{j : Fin (n + 1) | triangularWalkEquivFun (n + 1) (appendTriStepEquiv n (s, γ)) j = t} =
        #{j : Fin n | triangularWalkEquivFun n γ j = t} + (if s = t then 1 else 0) := by
    intro t
    have hsum : ∀ {m : ℕ} (g : Fin m → TriStep),
        #{j : Fin m | g j = t} = ∑ j : Fin m, if g j = t then 1 else 0 := fun g ↦ by simp
    rw [hsum, hsum, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [appendTriStepEquiv, appendTriFunEquiv]
    · simp [appendTriStepEquiv, appendTriFunEquiv]
  rw [hcnt .U, hcnt .V]
  cases s <;> simp [triStepScalar, pow_succ'] <;> ring

/-- Path expansion of `(triangularHopping Q i) ^ n` over all length-`n` chiral triangular walks. -/
theorem triangularHopping_pow_eq_sum (Q : Rˣ) (i : R) (n : ℕ) :
    triangularHopping Q i ^ n =
      ∑ γ : TriangularWalk n,
        ((-i) ^ #{j : Fin n | triangularWalkEquivFun n γ j = .U} *
            i ^ #{j : Fin n | triangularWalkEquivFun n γ j = .V} *
            ((Q ^ triWalkSignedArea γ : Rˣ) : R)) •
          QuantumTorus.basis (γ.1.vertex (Fin.last n) 0) (γ.1.vertex (Fin.last n) 1) := by
  induction n with
  | zero =>
    have hcard : Fintype.card (TriangularWalk 0) = 1 := by
      rw [Fintype.card_congr (triangularWalkEquivFun 0)]; simp
    have hsub : Subsingleton (TriangularWalk 0) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    let γ₀ : TriangularWalk 0 := triangularWalkOfFun Fin.elim0
    rw [pow_zero, Fintype.sum_eq_single γ₀ (fun γ hne ↦ absurd (Subsingleton.elim γ γ₀) hne)]
    have hv0 : γ₀.1.vertex 0 = 0 := γ₀.2
    simp [triWalkSignedArea_def, hv0]
  | succ n ih =>
    rw [pow_succ', ih, triangularHopping_eq_sum_triStep, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm, QuantumTorus.basis_mul_basis, smul_smul]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (appendTriStepEquiv n) _ _ fun ⟨s, γ⟩ ↦ ?_
    rw [appendTriStepEquiv_last_vertex, appendTriStepEquiv_signedArea,
      appendTriStepEquiv_phase, zpow_add, Units.val_mul]
    congr 1
    · ring
    · simp only [Pi.add_apply, add_comm]

/-- When `3` does not divide `n`, the constant term of `(triangularHopping Q i) ^ n` vanishes. -/
theorem triangularHopping_pow_constTerm_of_not_dvd (Q : Rˣ) (i : R) {n : ℕ} (hnd : ¬ 3 ∣ n) :
    QuantumTorus.constTerm Q (triangularHopping Q i ^ n) = 0 := by
  rw [triangularHopping_pow_eq_sum, map_sum]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  rw [map_smul, QuantumTorus.constTerm_basis, smul_eq_mul]
  have hne : ¬ (γ.1.vertex (Fin.last n) 0 = 0 ∧ γ.1.vertex (Fin.last n) 1 = 0) := by
    rintro ⟨h0, h1⟩
    have hlast : γ.1.vertex (Fin.last n) = 0 := by ext a; fin_cases a <;> simp [h0, h1]
    have hbal := (closedTriangularWalk_counts_iff γ).mp hlast
    have hsum := triStep_counts_sum (triangularWalkEquivFun n γ)
    exact hnd ⟨#{j : Fin n | triangularWalkEquivFun n γ j = .U}, by omega⟩
  simp [hne]

/-- **Chiral triangular quantum torus hopping formula**: for `i ^ 2 = -1`, the constant term of
`(U + V + W)^(3 * m)` in `QuantumTorus Q` is the signed-area generating polynomial
`∑_A C_{3m}(A) Q^A`. -/
theorem triangularHopping_pow_constTerm (Q : Rˣ) (i : R) (hi : i ^ 2 = -1) (m : ℕ) :
    QuantumTorus.constTerm Q (triangularHopping Q i ^ (3 * m)) =
      ∑ A ∈ Finset.Icc (-(((3 * m : ℕ) : ℤ) ^ 2)) (((3 * m : ℕ) : ℤ) ^ 2),
        (triangularAreaCount (3 * m) A : R) * ((Q ^ A : Rˣ) : R) := by
  rw [triangularHopping_pow_eq_sum, map_sum]
  simp_rw [map_smul, QuantumTorus.constTerm_basis, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hclosed :
      (∑ γ : TriangularWalk (3 * m),
        if γ.1.vertex (Fin.last (3 * m)) 0 = 0 ∧ γ.1.vertex (Fin.last (3 * m)) 1 = 0 then
          (-i) ^ #{j | triangularWalkEquivFun (3 * m) γ j = .U} *
            i ^ #{j | triangularWalkEquivFun (3 * m) γ j = .V} *
            ((Q ^ triWalkSignedArea γ : Rˣ) : R)
        else 0) =
      ∑ γ : ClosedTriangularWalk (3 * m),
        ((Q ^ triWalkSignedArea γ.toTriangularWalk : Rˣ) : R) := by
    rw [← Finset.sum_filter]; symm
    refine Finset.sum_bij (fun γ _ ↦ γ.toTriangularWalk) (fun γ _ ↦ by simp [γ.2.2])
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : TriangularWalk (3 * m) ↦ x.1) h))
      (fun γ hγ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
        exact ⟨⟨γ.1, γ.2, by ext a; fin_cases a <;> simp [hγ.1, hγ.2]⟩, Finset.mem_univ _, rfl⟩)
      (fun γ _ ↦ by
        have hbal := (closedTriangularWalk_counts_iff γ.toTriangularWalk).mp γ.2.2
        have hneg : (-i) * i = 1 := by linear_combination -hi
        rw [hbal.1, ← mul_pow, hneg, one_pow, one_mul])
  rw [hclosed, ← Finset.sum_fiberwise_of_maps_to
    (fun γ (_ : γ ∈ Finset.univ) ↦ triWalkSignedArea_mem_Icc γ)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [triangularAreaCount_def]
  trans ∑ _γ ∈ Finset.univ.filter (fun γ : ClosedTriangularWalk (3 * m) ↦
      triWalkSignedArea γ.toTriangularWalk = A), ((Q ^ A : Rˣ) : R)
  · exact Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.mp hγ).2]
  · rw [Finset.sum_const, nsmul_eq_mul]

/-- Closed walk witness for Figure 2 top (`[U, V, W]`, `fig1bis.pdf`, ``,
`OuvryPolychronakos.tex:574-578`). -/
def fig2TopWalk : ClosedTriangularWalk 3 :=
  ⟨(triangularWalkOfFun ![.U, .V, .W]).1, (triangularWalkOfFun ![.U, .V, .W]).2, by
    rw [closedTriangularWalk_counts_iff]
    simp only [triangularWalkEquivFun_apply, triangularWalkOfFun_stepVec, TriStep.ofVec_toVec]
    decide⟩

theorem fig2TopWalk_signedArea : triWalkSignedArea fig2TopWalk.toTriangularWalk = 1 := by decide

theorem fig2TopWalk_polygon_signedArea :
    fig2TopWalk.toEquilateralPolygon.signedArea EuclideanGeometry.stdPlaneOrientation =
      Real.sqrt 3 / 4 := by
  rw [signedArea_toEquilateralPolygon, fig2TopWalk_signedArea]; simp

/-- Figure 2 top operator product (`fig1bis.pdf`, ``,
`OuvryPolychronakos.tex:574-578`): `W * V * U = Q • 1`. -/
theorem fig2Top_op_prod (Q : Rˣ) (i : R) (hi : i ^ 2 = -1) :
    triOpW Q * triOpV Q i * triOpU Q i = (Q : R) • (1 : QuantumTorus Q) := by
  rw [triOpW_eq_basis, triOpV_eq_basis, triOpU_eq_basis]
  simp only [smul_mul_assoc, mul_smul_comm, QuantumTorus.basis_mul_basis, smul_smul,
    QuantumTorus.one_def]
  norm_num
  have hQ : (Q : R) ^ 2 * ((Q⁻¹ : Rˣ) : R) = (Q : R) := by
    rw [sq, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [← neg_smul]
  congr 1
  calc -(i * (i * (Q : R) ^ 2 * ((Q⁻¹ : Rˣ) : R)))
      = -(i ^ 2) * ((Q : R) ^ 2 * ((Q⁻¹ : Rˣ) : R)) := by ring
    _ = (Q : R) := by rw [hi, hQ]; ring

/-- Closed walk witness for Figure 2 bottom (`[U, W, V]`, `fig1bis.pdf`, ``,
`OuvryPolychronakos.tex:574-578`). -/
def fig2BotWalk : ClosedTriangularWalk 3 :=
  ⟨(triangularWalkOfFun ![.U, .W, .V]).1, (triangularWalkOfFun ![.U, .W, .V]).2, by
    rw [closedTriangularWalk_counts_iff]
    simp only [triangularWalkEquivFun_apply, triangularWalkOfFun_stepVec, TriStep.ofVec_toVec]
    decide⟩

theorem fig2BotWalk_signedArea : triWalkSignedArea fig2BotWalk.toTriangularWalk = -1 := by decide

theorem fig2BotWalk_polygon_signedArea :
    fig2BotWalk.toEquilateralPolygon.signedArea EuclideanGeometry.stdPlaneOrientation =
      -(Real.sqrt 3 / 4) := by
  rw [signedArea_toEquilateralPolygon, fig2BotWalk_signedArea]; simp

/-- Figure 2 bottom operator product (`fig1bis.pdf`, ``,
`OuvryPolychronakos.tex:574-578`): `V * W * U = Q⁻¹ • 1`. -/
theorem fig2Bot_op_prod (Q : Rˣ) (i : R) (hi : i ^ 2 = -1) :
    triOpV Q i * triOpW Q * triOpU Q i = ((Q⁻¹ : Rˣ) : R) • (1 : QuantumTorus Q) := by
  rw [triOpV_eq_basis, triOpW_eq_basis, triOpU_eq_basis]
  simp only [smul_mul_assoc, mul_smul_comm, QuantumTorus.basis_mul_basis, smul_smul,
    QuantumTorus.one_def]
  norm_num
  rw [← neg_smul]
  congr 1
  calc -(i * (i * ((Q⁻¹ : Rˣ) : R)))
      = -(i ^ 2) * ((Q⁻¹ : Rˣ) : R) := by ring
    _ = ((Q⁻¹ : Rˣ) : R) := by rw [hi]; ring

/-- Closed walk witness for Figure 3 top (`[V, V, W, U, W, U]`, `fig3bis.pdf`, ``,
`OuvryPolychronakos.tex:589-593`). -/
def fig3TopWalk : ClosedTriangularWalk 6 :=
  ⟨(triangularWalkOfFun ![.V, .V, .W, .U, .W, .U]).1,
    (triangularWalkOfFun ![.V, .V, .W, .U, .W, .U]).2, by
    rw [closedTriangularWalk_counts_iff]
    simp only [triangularWalkEquivFun_apply, triangularWalkOfFun_stepVec, TriStep.ofVec_toVec]
    decide⟩

theorem fig3TopWalk_signedArea : triWalkSignedArea fig3TopWalk.toTriangularWalk = 2 := by decide

theorem fig3TopWalk_polygon_signedArea :
    fig3TopWalk.toEquilateralPolygon.signedArea EuclideanGeometry.stdPlaneOrientation =
      Real.sqrt 3 / 2 := by
  rw [signedArea_toEquilateralPolygon, fig3TopWalk_signedArea]; push_cast; ring

/-- Figure 3 top operator product (`fig3bis.pdf`, ``,
`OuvryPolychronakos.tex:589-593`): `U * W * U * W * V^2 = Q^2 • 1`. -/
theorem fig3Top_op_prod (Q : Rˣ) (i : R) (hi : i ^ 2 = -1) :
    triOpU Q i * triOpW Q * triOpU Q i * triOpW Q * triOpV Q i ^ 2 =
      ((Q ^ 2 : Rˣ) : R) • (1 : QuantumTorus Q) := by
  rw [sq, triOpU_eq_basis, triOpW_eq_basis, triOpV_eq_basis]
  simp only [smul_mul_assoc, mul_smul_comm, QuantumTorus.basis_mul_basis, smul_smul,
    QuantumTorus.one_def]
  norm_num
  have hQ : ((Q⁻¹ : Rˣ) : R) * ((Q⁻¹ : Rˣ) : R) * (Q : R) ^ 4 = (Q : R) ^ 2 := by
    have hQi : ((Q⁻¹ : Rˣ) : R) * (Q : R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc ((Q⁻¹ : Rˣ) : R) * ((Q⁻¹ : Rˣ) : R) * (Q : R) ^ 4
        = (((Q⁻¹ : Rˣ) : R) * (Q : R)) * (((Q⁻¹ : Rˣ) : R) * (Q : R)) * (Q : R) ^ 2 := by ring
      _ = (Q : R) ^ 2 := by rw [hQi]; ring
  congr 1
  calc i * (i * ((Q⁻¹ : Rˣ) : R)) * (i * (i * ((Q⁻¹ : Rˣ) : R)) * (Q : R) ^ 4)
      = (i ^ 2) * (i ^ 2) * (((Q⁻¹ : Rˣ) : R) * ((Q⁻¹ : Rˣ) : R) * (Q : R) ^ 4) := by ring
    _ = (Q : R) ^ 2 := by rw [hi, hQ]; ring

/-- Closed walk witness for Figure 3 bottom (`[V, V, W, W, U, U]`, `fig3bis.pdf`,
``, `OuvryPolychronakos.tex:589-593`). -/
def fig3BotWalk : ClosedTriangularWalk 6 :=
  ⟨(triangularWalkOfFun ![.V, .V, .W, .W, .U, .U]).1,
    (triangularWalkOfFun ![.V, .V, .W, .W, .U, .U]).2, by
    rw [closedTriangularWalk_counts_iff]
    simp only [triangularWalkEquivFun_apply, triangularWalkOfFun_stepVec, TriStep.ofVec_toVec]
    decide⟩

theorem fig3BotWalk_signedArea : triWalkSignedArea fig3BotWalk.toTriangularWalk = 4 := by decide

theorem fig3BotWalk_polygon_signedArea :
    fig3BotWalk.toEquilateralPolygon.signedArea EuclideanGeometry.stdPlaneOrientation =
      Real.sqrt 3 := by
  rw [signedArea_toEquilateralPolygon, fig3BotWalk_signedArea]; push_cast; ring

/-- Figure 3 bottom operator product (`fig3bis.pdf`, ``,
`OuvryPolychronakos.tex:589-593`): `U^2 * W^2 * V^2 = Q^4 • 1`. -/
theorem fig3Bot_op_prod (Q : Rˣ) (i : R) (hi : i ^ 2 = -1) :
    triOpU Q i ^ 2 * triOpW Q ^ 2 * triOpV Q i ^ 2 =
      ((Q ^ 4 : Rˣ) : R) • (1 : QuantumTorus Q) := by
  rw [sq, sq, sq, triOpU_eq_basis, triOpW_eq_basis, triOpV_eq_basis]
  simp only [smul_mul_assoc, mul_smul_comm, QuantumTorus.basis_mul_basis, smul_smul,
    QuantumTorus.one_def]
  norm_num
  have hQi : ((Q⁻¹ : Rˣ) : R) * (Q : R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  congr 1
  calc i * (i * ((Q⁻¹ : Rˣ) : R)) * (i * (i * (Q : R)) * (Q : R) ^ 4)
      = (i ^ 2) * (i ^ 2) * (((Q⁻¹ : Rˣ) : R) * (Q : R)) * (Q : R) ^ 4 := by ring
    _ = (Q : R) ^ 4 := by rw [hi, hQi]; ring

end TriangularExpansion

end TriangularWalks

end Papers.arxiv_2110_09394
