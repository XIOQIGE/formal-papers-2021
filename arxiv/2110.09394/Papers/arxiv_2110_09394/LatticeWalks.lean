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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Signed Area Enumeration for Square Lattice Walks and Quantum Torus Hopping

Formalization of the introductory section of Ouvry--Polychronakos, *Signed area enumeration for
lattice walks* (`arXiv:2110.09394v3`, Section 1, `OuvryPolychronakos.tex:51-151`, Figure 1,
and equation ``), proved under standard Lean axioms:

* **Square lattice walks and enumeration**: closed square-lattice walks of length `n` starting and
  ending at the origin (`SquareWalk`, `ClosedSquareWalk`), diagonal coordinate bijection to pairs
  of binary walks, vanishing for odd lengths (`card_closedSquareWalk_odd`), and the squared central
  binomial count `((2 * n).choose n) ^ 2` for even lengths (`card_closedSquareWalk_even`).
* **Winding sectors, algebraic area, discrete Stokes, and isoperimetric bound**: ray-crossing cell
  winding numbers (`cellWinding`), finite support outside the bounding box
  (`cellWinding_eq_zero_of_not_mem_box`), sector areas (`sectorArea`), signed algebraic area
  (`walkSignedArea`), discrete Stokes theorem (`sum_cellWinding_eq_walkSignedArea`,
  `walkSignedArea_eq_sum_sectorArea`), compatibility with canonical `Polygon.signedArea`
  (`signedArea_toPolygon_eq_walkSignedArea`), the sharp isoperimetric area bound
  `|walkSignedArea γ.toSquareWalk| ≤ ⌊n^2 / 16⌋` (`walkSignedArea_closed_abs_le_div_sixteen`)
  with width-`m` tight square-loop witness (`squareLoopWalk`, `walkSignedArea_squareLoopWalk`),
  and area-count symmetry (`squareAreaCount`, `sum_squareAreaCount_even_div_sixteen`,
  `squareAreaCount_neg`).
* **Figure 1 witness**: explicit 36-step closed walk `fig1Walk` with algebraic area `16`,
  sector areas `S_2 = 2`, `S_1 = 14`, `S_{-1} = 2`, and interior `0`-winding cell `(1, -2)`.
* **Quantum torus hopping formula (``, ``, ``)**:
  explicit hopping algebra inverse and commutator relations (`yInv_mul_xInv_mul_y_mul_x`), and for
  `squareHopping Q = x + x⁻¹ + y + y⁻¹` in `QuantumTorus Q`, the constant term of
  `(squareHopping Q) ^ n` equals `∑_{A=-⌊n^2/16⌋}^{⌊n^2/16⌋} C_n(A) Q^A`
  (`squareHopping_pow_constTerm`, `coeff_T_constTerm_squareHopping_pow`), together with the
  explicit `n = 4` evaluation `C_4(0) = 28`, `C_4(±1) = 4`.
-/

public section

open scoped Finset EuclideanGeometry
open Combinatorics

namespace Papers.arxiv_2110_09394

/-! ### 1. Square Lattice Walks and Closed Walk Enumeration -/

/-- The four nearest-neighbor step vectors `{(±1, 0), (0, ±1)}` of the planar square lattice. -/
def squareStepSet : Set (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}

/-- Definitional characterization of `squareStepSet`. -/
theorem squareStepSet_def :
    squareStepSet = {![1, 0], ![-1, 0], ![0, 1], ![0, -1]} := by rfl

/-- Membership characterization for `squareStepSet`. -/
@[simp, grind =] theorem mem_squareStepSet_iff {v : Fin 2 → ℤ} :
    v ∈ squareStepSet ↔ v = ![1, 0] ∨ v = ![-1, 0] ∨ v = ![0, 1] ∨ v = ![0, -1] := by
  rw [squareStepSet_def]; rfl

/-- Square-lattice walks of length `n` starting at the origin `0 : Fin 2 → ℤ`. -/
abbrev SquareWalk (n : ℕ) : Type :=
  {γ : LatticeStepPath squareStepSet n // γ.vertex 0 = 0}

/-- Closed square-lattice walks of length `n` starting and ending at the origin `0 : Fin 2 → ℤ`. -/
abbrev ClosedSquareWalk (n : ℕ) : Type :=
  {γ : LatticeStepPath squareStepSet n // γ.vertex 0 = 0 ∧ γ.vertex (Fin.last n) = 0}

/-- Forget the closing condition to view a `ClosedSquareWalk n` as a `SquareWalk n`. -/
def ClosedSquareWalk.toSquareWalk {n : ℕ} (γ : ClosedSquareWalk n) : SquareWalk n :=
  ⟨γ.1, γ.2.1⟩

/-- Definitional characterization of `ClosedSquareWalk.toSquareWalk`. -/
theorem ClosedSquareWalk.toSquareWalk_def {n : ℕ} (γ : ClosedSquareWalk n) :
    γ.toSquareWalk = ⟨γ.1, γ.2.1⟩ := by rfl

/-- The underlying `LatticeStepPath` of `γ.toSquareWalk` is `γ.1`. -/
@[simp, grind =] theorem ClosedSquareWalk.toSquareWalk_val {n : ℕ} (γ : ClosedSquareWalk n) :
    γ.toSquareWalk.1 = γ.1 := by rfl

/-- Diagonal step encoding `Bool × Bool → (Fin 2 → ℤ)` mapping `(b₁, b₂)` to the unique square
step `(dx, dy)` with `dx + dy = ±1` according to `b₁` and `dx - dy = ±1` according to `b₂`. -/
def stepOfBoolPair : Bool × Bool → (Fin 2 → ℤ)
  | (true, true) => ![1, 0]
  | (false, false) => ![-1, 0]
  | (true, false) => ![0, 1]
  | (false, true) => ![0, -1]

/-- Definitional equation for `stepOfBoolPair`. -/
theorem stepOfBoolPair_def (b : Bool × Bool) :
    stepOfBoolPair b = match b with
      | (true, true) => ![1, 0]
      | (false, false) => ![-1, 0]
      | (true, false) => ![0, 1]
      | (false, true) => ![0, -1] := by rfl

/-- Evaluation of `stepOfBoolPair` on `(true, true)`. -/
@[simp] theorem stepOfBoolPair_tt : stepOfBoolPair (true, true) = ![1, 0] := by rfl
/-- Evaluation of `stepOfBoolPair` on `(false, false)`. -/
@[simp] theorem stepOfBoolPair_ff : stepOfBoolPair (false, false) = ![-1, 0] := by rfl
/-- Evaluation of `stepOfBoolPair` on `(true, false)`. -/
@[simp] theorem stepOfBoolPair_tf : stepOfBoolPair (true, false) = ![0, 1] := by rfl
/-- Evaluation of `stepOfBoolPair` on `(false, true)`. -/
@[simp] theorem stepOfBoolPair_ft : stepOfBoolPair (false, true) = ![0, -1] := by rfl

/-- Every vector produced by `stepOfBoolPair` belongs to `squareStepSet`. -/
theorem stepOfBoolPair_mem (b : Bool × Bool) : stepOfBoolPair b ∈ squareStepSet := by
  rcases b with ⟨_ | _, _ | _⟩ <;> simp

/-- Inverse diagonal decoding `(Fin 2 → ℤ) → Bool × Bool` on `squareStepSet`. -/
def boolPairOfStep (v : Fin 2 → ℤ) : Bool × Bool :=
  (decide (v 0 + v 1 = 1), decide (v 0 - v 1 = 1))

/-- Definitional equation for `boolPairOfStep`. -/
theorem boolPairOfStep_def (v : Fin 2 → ℤ) :
    boolPairOfStep v = (decide (v 0 + v 1 = 1), decide (v 0 - v 1 = 1)) := by rfl

@[simp] theorem boolPairOfStep_stepOfBoolPair (b : Bool × Bool) :
    boolPairOfStep (stepOfBoolPair b) = b := by
  rcases b with ⟨_ | _, _ | _⟩ <;> decide

theorem stepOfBoolPair_boolPairOfStep {v : Fin 2 → ℤ} (hv : v ∈ squareStepSet) :
    stepOfBoolPair (boolPairOfStep v) = v := by
  rcases mem_squareStepSet_iff.mp hv with rfl | rfl | rfl | rfl <;> decide

private theorem stepOfBoolPair_add_coords (b : Bool × Bool) :
    stepOfBoolPair b 0 + stepOfBoolPair b 1 = if b.1 then 1 else -1 := by
  rcases b with ⟨_ | _, _ | _⟩ <;> decide

private theorem stepOfBoolPair_sub_coords (b : Bool × Bool) :
    stepOfBoolPair b 0 - stepOfBoolPair b 1 = if b.2 then 1 else -1 := by
  rcases b with ⟨_ | _, _ | _⟩ <;> decide

private theorem filter_lt_succ_eq_insert {n : ℕ} (i : Fin n) :
    Finset.univ.filter (fun j : Fin n ↦ j.val < i.succ.val) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ j.val < i.castSucc.val)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
    Fin.val_castSucc, Fin.ext_iff]
  omega

/-- Construct a `SquareWalk n` from a sequence of `n` diagonal step bits `Fin n → Bool × Bool`. -/
def squareWalkOfFun {n : ℕ} (f : Fin n → Bool × Bool) : SquareWalk n :=
  ⟨⟨fun t ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t.val), stepOfBoolPair (f j),
    fun i ↦ by
      rw [filter_lt_succ_eq_insert i, Finset.sum_insert]
      · rw [add_sub_cancel_right]
        exact stepOfBoolPair_mem (f i)
      · simp⟩,
    by simp⟩

/-- Definitional formula for the vertices of `squareWalkOfFun`. -/
theorem squareWalkOfFun_vertex {n : ℕ} (f : Fin n → Bool × Bool) (t : Fin (n + 1)) :
    (squareWalkOfFun f).1.vertex t =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t.val), stepOfBoolPair (f j) := by rfl

/-- The `i`-th step vector of `squareWalkOfFun f` is `stepOfBoolPair (f i)`. -/
@[simp, grind =] theorem squareWalkOfFun_stepVec {n : ℕ} (f : Fin n → Bool × Bool) (i : Fin n) :
    (squareWalkOfFun f).1.stepVec i = stepOfBoolPair (f i) := by
  rw [LatticeStepPath.stepVec_def, squareWalkOfFun_vertex, squareWalkOfFun_vertex,
    filter_lt_succ_eq_insert i, Finset.sum_insert (by simp), add_sub_cancel_right]

/-- Equivalence between length-`n` square lattice walks from the origin and functions
`Fin n → Bool × Bool` via rotated diagonal coordinates. -/
def squareWalkEquivFun (n : ℕ) : SquareWalk n ≃ (Fin n → Bool × Bool) where
  toFun γ i := boolPairOfStep (γ.1.stepVec i)
  invFun := squareWalkOfFun
  left_inv γ := by
    apply Subtype.ext
    apply LatticeStepPath.ext_start_stepVec
    · exact (squareWalkOfFun _).2.trans γ.2.symm
    · intro i
      rw [squareWalkOfFun_stepVec]
      exact stepOfBoolPair_boolPairOfStep (γ.1.stepVec_mem i)
  right_inv f := by
    funext i
    simp

/-- Evaluation of `squareWalkEquivFun`. -/
@[simp, grind =] theorem squareWalkEquivFun_apply {n : ℕ} (γ : SquareWalk n) (i : Fin n) :
    squareWalkEquivFun n γ i = boolPairOfStep (γ.1.stepVec i) := by rfl

/-- Evaluation of `(squareWalkEquivFun n).symm`. -/
@[simp, grind =] theorem squareWalkEquivFun_symm_apply {n : ℕ} (f : Fin n → Bool × Bool) :
    (squareWalkEquivFun n).symm f = squareWalkOfFun f := by rfl

/-- `SquareWalk n` is finite, of cardinality `4 ^ n`. -/
instance instFintypeSquareWalk (n : ℕ) : Fintype (SquareWalk n) :=
  Fintype.ofEquiv (Fin n → Bool × Bool) (squareWalkEquivFun n).symm

/-- `ClosedSquareWalk n` is finite. -/
instance instFintypeClosedSquareWalk (n : ℕ) : Fintype (ClosedSquareWalk n) :=
  Fintype.ofEquiv {γ : SquareWalk n // γ.1.vertex (Fin.last n) = 0}
    { toFun := fun γ ↦ ⟨γ.1.1, γ.1.2, γ.2⟩
      invFun := fun γ ↦ ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Vertex `t` of a `SquareWalk n` is the sum of its first `t` step vectors. -/
theorem squareWalk_vertex_eq_sum {n : ℕ} (γ : SquareWalk n) (t : Fin (n + 1)) :
    γ.1.vertex t =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t.val), γ.1.stepVec j := by
  have h := congrArg (fun w : SquareWalk n ↦ w.1.vertex t)
    ((squareWalkEquivFun n).symm_apply_apply γ)
  rw [squareWalkEquivFun_symm_apply, squareWalkOfFun_vertex] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ ↦
    stepOfBoolPair_boolPairOfStep (γ.1.stepVec_mem j)

/-- Endpoint of a `SquareWalk n` is the sum of all its step vectors. -/
theorem squareWalk_last_eq_sum {n : ℕ} (γ : SquareWalk n) :
    γ.1.vertex (Fin.last n) = ∑ j : Fin n, γ.1.stepVec j := by
  rw [squareWalk_vertex_eq_sum]
  congr 1
  ext j
  simp

private theorem sum_ite_one_neg_one {n : ℕ} (p : Fin n → Bool) :
    ∑ i : Fin n, (if p i then (1 : ℤ) else -1) =
      2 * (#{i : Fin n | p i = true} : ℤ) - (n : ℤ) := by
  have h1 : ∀ i : Fin n, (if p i then (1 : ℤ) else -1) =
      (if p i = true then (2 : ℤ) else 0) - 1 := by
    intro i; cases p i <;> decide
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem squareWalkOfFun_last_eq_zero_iff {n : ℕ} (f : Fin n → Bool × Bool) :
    (squareWalkOfFun f).1.vertex (Fin.last n) = 0 ↔
      2 * #{i : Fin n | (f i).1 = true} = n ∧ 2 * #{i : Fin n | (f i).2 = true} = n := by
  have hlast : (squareWalkOfFun f).1.vertex (Fin.last n) = ∑ i : Fin n, stepOfBoolPair (f i) := by
    rw [squareWalk_last_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ squareWalkOfFun_stepVec f i
  have hsum : (squareWalkOfFun f).1.vertex (Fin.last n) 0 +
      (squareWalkOfFun f).1.vertex (Fin.last n) 1 =
      2 * (#{i : Fin n | (f i).1 = true} : ℤ) - (n : ℤ) := by
    rw [hlast, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    simp_rw [stepOfBoolPair_add_coords]
    exact sum_ite_one_neg_one (fun i ↦ (f i).1)
  have hdiff : (squareWalkOfFun f).1.vertex (Fin.last n) 0 -
      (squareWalkOfFun f).1.vertex (Fin.last n) 1 =
      2 * (#{i : Fin n | (f i).2 = true} : ℤ) - (n : ℤ) := by
    rw [hlast, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
    simp_rw [stepOfBoolPair_sub_coords]
    exact sum_ite_one_neg_one (fun i ↦ (f i).2)
  have hvec : (squareWalkOfFun f).1.vertex (Fin.last n) = 0 ↔
      (squareWalkOfFun f).1.vertex (Fin.last n) 0 = 0 ∧
        (squareWalkOfFun f).1.vertex (Fin.last n) 1 = 0 := by
    constructor
    · intro h; simp [h]
    · rintro ⟨h0, h1⟩; ext a; fin_cases a <;> simp [h0, h1]
  rw [hvec]
  omega

private theorem closedSquareWalk_boolPair_balanced {n : ℕ} (γ : ClosedSquareWalk n) :
    let f := squareWalkEquivFun n γ.toSquareWalk
    2 * #{i : Fin n | (f i).1 = true} = n ∧ 2 * #{i : Fin n | (f i).2 = true} = n := by
  intro f
  have heq : squareWalkOfFun f = γ.toSquareWalk := by
    rw [← squareWalkEquivFun_symm_apply]
    exact (squareWalkEquivFun n).symm_apply_apply γ.toSquareWalk
  have h0 : (squareWalkOfFun f).1.vertex (Fin.last n) = 0 := by
    rw [heq, ClosedSquareWalk.toSquareWalk_val, γ.2.2]
  exact (squareWalkOfFun_last_eq_zero_iff f).mp h0

/-- There are no closed square-lattice walks of odd length `2 * n + 1`. -/
theorem card_closedSquareWalk_odd (n : ℕ) :
    Fintype.card (ClosedSquareWalk (2 * n + 1)) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun γ ↦ ?_⟩
  have hbal := closedSquareWalk_boolPair_balanced γ
  omega

/-- Equivalence between length-`2 * n` closed square walks and pairs of `n`-element subsets of
`Fin (2 * n)` (via the two independent balanced diagonal projections). -/
def closedSquareWalkEquivFinsetProd (n : ℕ) :
    ClosedSquareWalk (2 * n) ≃
      {s : Finset (Fin (2 * n)) // s.card = n} × {s : Finset (Fin (2 * n)) // s.card = n} where
  toFun γ :=
    let f := squareWalkEquivFun (2 * n) γ.toSquareWalk
    (⟨Finset.univ.filter (fun i : Fin (2 * n) ↦ (f i).1 = true),
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
          (closedSquareWalk_boolPair_balanced γ).1⟩,
     ⟨Finset.univ.filter (fun i : Fin (2 * n) ↦ (f i).2 = true),
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
          (closedSquareWalk_boolPair_balanced γ).2⟩)
  invFun p :=
    let f : Fin (2 * n) → Bool × Bool := fun i ↦ (decide (i ∈ p.1.1), decide (i ∈ p.2.1))
    ⟨(squareWalkOfFun f).1, (squareWalkOfFun f).2, by
      rw [squareWalkOfFun_last_eq_zero_iff]
      have h1 : Finset.univ.filter (fun i : Fin (2 * n) ↦ (f i).1 = true) = p.1.1 := by
        ext i; simp [f]
      have h2 : Finset.univ.filter (fun i : Fin (2 * n) ↦ (f i).2 = true) = p.2.1 := by
        ext i; simp [f]
      rw [h1, h2, p.1.2, p.2.2]; exact ⟨rfl, rfl⟩⟩
  left_inv γ := by
    apply Subtype.ext
    have hfun : (fun i : Fin (2 * n) ↦
        (decide (i ∈ Finset.univ.filter (fun j ↦
          (squareWalkEquivFun (2 * n) γ.toSquareWalk j).1 = true)),
         decide (i ∈ Finset.univ.filter (fun j ↦
          (squareWalkEquivFun (2 * n) γ.toSquareWalk j).2 = true)))) =
        squareWalkEquivFun (2 * n) γ.toSquareWalk := by
      funext i
      cases h1 : (squareWalkEquivFun (2 * n) γ.toSquareWalk i).1 <;>
        cases h2 : (squareWalkEquivFun (2 * n) γ.toSquareWalk i).2 <;>
        simp
    have h : squareWalkOfFun (squareWalkEquivFun (2 * n) γ.toSquareWalk) = γ.toSquareWalk := by
      rw [← squareWalkEquivFun_symm_apply]
      exact (squareWalkEquivFun (2 * n)).symm_apply_apply γ.toSquareWalk
    dsimp only
    rw [hfun]
    exact congrArg (fun w : SquareWalk (2 * n) ↦ w.1) h
  right_inv p := by
    rcases p with ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩
    apply Prod.ext <;> apply Subtype.ext <;> ext i <;> simp

/-- The number of closed square-lattice walks of even length `2 * n` starting and ending at the
origin is `((2 * n).choose n) ^ 2`. -/
theorem card_closedSquareWalk_even (n : ℕ) :
    Fintype.card (ClosedSquareWalk (2 * n)) = ((2 * n).choose n) ^ 2 := by
  rw [Fintype.card_congr (closedSquareWalkEquivFinsetProd n), Fintype.card_prod, sq]
  have hcard : Fintype.card {s : Finset (Fin (2 * n)) // s.card = n} = (2 * n).choose n := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun s : Finset (Fin (2 * n)) ↦ s.card = n) =
        Finset.powersetCard n (Finset.univ : Finset (Fin (2 * n))) := by
      ext s; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]

/-! ### 2. Winding Sectors, Algebraic Area, Discrete Stokes, and Polygon Bridge -/

/-- Horizontal ray-crossing winding number of a closed square walk `γ` around the unit cell
`[c.1, c.1 + 1] × [c.2, c.2 + 1]`. -/
def cellWinding {n : ℕ} (γ : ClosedSquareWalk n) (c : ℤ × ℤ) : ℤ :=
  ∑ i : Fin n,
    if c.1 < γ.1.vertex i.castSucc 0 then
      if γ.1.stepVec i = ![0, 1] ∧ γ.1.vertex i.castSucc 1 = c.2 then 1
      else if γ.1.stepVec i = ![0, -1] ∧ γ.1.vertex i.succ 1 = c.2 then -1
      else 0
    else 0

/-- Definitional expansion of `cellWinding`. -/
theorem cellWinding_def {n : ℕ} (γ : ClosedSquareWalk n) (c : ℤ × ℤ) :
    cellWinding γ c =
      ∑ i : Fin n,
        if c.1 < γ.1.vertex i.castSucc 0 then
          if γ.1.stepVec i = ![0, 1] ∧ γ.1.vertex i.castSucc 1 = c.2 then 1
          else if γ.1.stepVec i = ![0, -1] ∧ γ.1.vertex i.succ 1 = c.2 then -1
          else 0
        else 0 := by rfl

/-- Signed algebraic area `∑ x_i Δy_i` of a square walk `γ`. -/
def walkSignedArea {n : ℕ} (γ : SquareWalk n) : ℤ :=
  ∑ i : Fin n, γ.1.vertex i.castSucc 0 * γ.1.stepVec i 1

/-- Definitional expansion of `walkSignedArea`. -/
theorem walkSignedArea_def {n : ℕ} (γ : SquareWalk n) :
    walkSignedArea γ = ∑ i : Fin n, γ.1.vertex i.castSucc 0 * γ.1.stepVec i 1 := by rfl

/-- Coordinate bound for every vertex of a `SquareWalk n`: each coordinate lies in `[-n, n]`. -/
theorem squareWalk_vertex_bounds {n : ℕ} (γ : SquareWalk n) (t : Fin (n + 1)) (a : Fin 2) :
    -(n : ℤ) ≤ γ.1.vertex t a ∧ γ.1.vertex t a ≤ n := by
  rcases t with ⟨k, hk⟩
  have hle : ∀ j (hj : j ≤ n),
      -(j : ℤ) ≤ γ.1.vertex ⟨j, Nat.lt_succ_of_le hj⟩ a ∧
        γ.1.vertex ⟨j, Nat.lt_succ_of_le hj⟩ a ≤ j := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : γ.1.vertex 0 a = 0 := congrFun γ.2 a
      change -(0 : ℤ) ≤ γ.1.vertex 0 a ∧ γ.1.vertex 0 a ≤ 0
      rw [h0]; norm_num
    | succ j ih =>
      intro hj
      obtain ⟨hlo, hhi⟩ := ih (Nat.le_of_succ_le hj)
      let i : Fin n := ⟨j, hj⟩
      have hv := congrFun (γ.1.vertex_succ_eq_add_stepVec i) a
      simp only [Pi.add_apply] at hv
      have hstep : -1 ≤ γ.1.stepVec i a ∧ γ.1.stepVec i a ≤ 1 := by
        rcases mem_squareStepSet_iff.mp (γ.1.stepVec_mem i) with hs | hs | hs | hs <;>
          (rw [hs]; fin_cases a <;> decide)
      change -(j + 1 : ℤ) ≤ γ.1.vertex i.succ a ∧ γ.1.vertex i.succ a ≤ (j + 1 : ℤ)
      rw [hv]
      change -(j : ℤ) ≤ γ.1.vertex i.castSucc a at hlo
      change γ.1.vertex i.castSucc a ≤ j at hhi
      omega
  obtain ⟨hlo, hhi⟩ := hle k (Nat.lt_succ_iff.mp hk)
  omega

/-- The ambient cell bounding box `[-n, n] × [-n, n]` for a length-`n` walk. -/
def walkBox (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

/-- Definitional characterization of `walkBox`. -/
theorem walkBox_def (n : ℕ) :
    walkBox n = Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n := by rfl

/-- Membership characterization for `walkBox`. -/
@[simp, grind =] theorem mem_walkBox_iff (n : ℕ) (c : ℤ × ℤ) :
    c ∈ walkBox n ↔ (-(n : ℤ) ≤ c.1 ∧ c.1 ≤ n) ∧ (-(n : ℤ) ≤ c.2 ∧ c.2 ≤ n) := by
  simp [walkBox_def]

private theorem vertical_crossing_eq_indicator_diff {n : ℕ} (γ : SquareWalk n) (y : ℤ)
    (i : Fin n) :
    (if γ.1.stepVec i = ![0, 1] ∧ γ.1.vertex i.castSucc 1 = y then (1 : ℤ)
      else if γ.1.stepVec i = ![0, -1] ∧ γ.1.vertex i.succ 1 = y then -1 else 0) =
      (if y < γ.1.vertex i.succ 1 then (1 : ℤ) else 0) -
        (if y < γ.1.vertex i.castSucc 1 then (1 : ℤ) else 0) := by
  have hv := congrFun (γ.1.vertex_succ_eq_add_stepVec i) 1
  simp only [Pi.add_apply] at hv
  rcases mem_squareStepSet_iff.mp (γ.1.stepVec_mem i) with hs | hs | hs | hs
  · rw [hs] at hv ⊢
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero] at hv
    have h1 : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 1] := by decide
    have h2 : (![1, 0] : Fin 2 → ℤ) ≠ ![0, -1] := by decide
    simp [h1, h2, hv]
  · rw [hs] at hv ⊢
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero] at hv
    have h1 : (![-1, 0] : Fin 2 → ℤ) ≠ ![0, 1] := by decide
    have h2 : (![-1, 0] : Fin 2 → ℤ) ≠ ![0, -1] := by decide
    simp [h1, h2, hv]
  · rw [hs] at hv ⊢
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv
    have h2 : (![0, 1] : Fin 2 → ℤ) ≠ ![0, -1] := by decide
    simp only [true_and, h2, false_and, ↓reduceIte, hv]
    split_ifs <;> omega
  · rw [hs] at hv ⊢
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv
    have h1 : (![0, -1] : Fin 2 → ℤ) ≠ ![0, 1] := by decide
    simp only [h1, false_and, true_and, ↓reduceIte, hv]
    split_ifs <;> omega

private theorem fin_sum_sub_telescope {n : ℕ} (g : Fin (n + 1) → ℤ) :
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hih : ∑ i : Fin n, (g i.succ.castSucc - g i.castSucc.castSucc) =
        g (Fin.last n).castSucc - g 0 := by
      simpa using ih (fun t ↦ g t.castSucc)
    change ∑ i : Fin n, (g i.castSucc.succ - g i.castSucc.castSucc) =
        g (Fin.last n).castSucc - g 0 at hih
    rw [hih, Fin.succ_last]
    ring

/-- General tight-box vanishing lemma: if every vertex of `γ` lies in `[xmin, xmax] × [ymin, ymax]`,
then `cellWinding γ c = 0` whenever `c` lies outside `[xmin, xmax] × [ymin, ymax]`. -/
theorem cellWinding_eq_zero_of_not_mem_box {n : ℕ} (γ : ClosedSquareWalk n)
    {xmin xmax ymin ymax : ℤ}
    (hbox : ∀ t : Fin (n + 1), xmin ≤ γ.1.vertex t 0 ∧ γ.1.vertex t 0 ≤ xmax ∧
      ymin ≤ γ.1.vertex t 1 ∧ γ.1.vertex t 1 ≤ ymax)
    {c : ℤ × ℤ} (hc : c ∉ Finset.Icc xmin xmax ×ˢ Finset.Icc ymin ymax) :
    cellWinding γ c = 0 := by
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hc
  by_cases hxhi : xmax < c.1
  · rw [cellWinding_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := (hbox i.castSucc).2.1
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  · by_cases hxlo : c.1 < xmin
    · rw [cellWinding_def]
      have hite : ∀ i : Fin n,
          (if c.1 < γ.1.vertex i.castSucc 0 then
            if γ.1.stepVec i = ![0, 1] ∧ γ.1.vertex i.castSucc 1 = c.2 then (1 : ℤ)
            else if γ.1.stepVec i = ![0, -1] ∧ γ.1.vertex i.succ 1 = c.2 then -1
            else 0
          else 0) =
          (if c.2 < γ.1.vertex i.succ 1 then (1 : ℤ) else 0) -
            (if c.2 < γ.1.vertex i.castSucc 1 then (1 : ℤ) else 0) := by
        intro i
        have hlt : c.1 < γ.1.vertex i.castSucc 0 := by have := (hbox i.castSucc).1; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
        exact vertical_crossing_eq_indicator_diff γ.toSquareWalk c.2 i
      simp_rw [hite]
      rw [fin_sum_sub_telescope (fun t ↦ if c.2 < γ.1.vertex t 1 then (1 : ℤ) else 0),
        γ.2.1, γ.2.2, sub_self]
    · have hy : c.2 < ymin ∨ ymax < c.2 := by omega
      rw [cellWinding_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi1 := (hbox i.castSucc).2.2
      have hi2 := (hbox i.succ).2.2
      split_ifs <;> omega

/-- Every cell with nonzero winding number lies in `walkBox n`. -/
theorem mem_walkBox_of_cellWinding_ne_zero {n : ℕ} (γ : ClosedSquareWalk n) {c : ℤ × ℤ}
    (h : cellWinding γ c ≠ 0) : c ∈ walkBox n := by
  by_contra hc
  rw [walkBox_def] at hc
  exact h (cellWinding_eq_zero_of_not_mem_box γ (fun t ↦
    ⟨(squareWalk_vertex_bounds γ.toSquareWalk t 0).1,
     (squareWalk_vertex_bounds γ.toSquareWalk t 0).2,
     (squareWalk_vertex_bounds γ.toSquareWalk t 1).1,
     (squareWalk_vertex_bounds γ.toSquareWalk t 1).2⟩) hc)

/-- The set of cells with nonzero winding number is finite. -/
theorem cellWinding_support_finite {n : ℕ} (γ : ClosedSquareWalk n) :
    {c : ℤ × ℤ | cellWinding γ c ≠ 0}.Finite :=
  (walkBox n).finite_toSet.subset fun _ h ↦ mem_walkBox_of_cellWinding_ne_zero γ h

/-- Number of unit cells in `walkBox n` with winding number `m`. For `m ≠ 0`, this equals the
total number of cells in `ℤ × ℤ` with winding number `m` (`sectorArea_eq_ncard_of_ne_zero`). -/
def sectorArea {n : ℕ} (γ : ClosedSquareWalk n) (m : ℤ) : ℕ :=
  #{c ∈ walkBox n | cellWinding γ c = m}

/-- Definitional expansion of `sectorArea`. -/
theorem sectorArea_def {n : ℕ} (γ : ClosedSquareWalk n) (m : ℤ) :
    sectorArea γ m = #{c ∈ walkBox n | cellWinding γ c = m} := by rfl

/-- For every nonzero winding number `m ≠ 0`, `sectorArea γ m` agrees with the box-independent
cardinality `Set.ncard {c : ℤ × ℤ | cellWinding γ c = m}`. -/
theorem sectorArea_eq_ncard_of_ne_zero {n : ℕ} (γ : ClosedSquareWalk n) {m : ℤ} (hm : m ≠ 0) :
    sectorArea γ m = Set.ncard {c : ℤ × ℤ | cellWinding γ c = m} := by
  rw [sectorArea_def, ← Set.ncard_coe_finset]
  congr 1
  ext c
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro h
  exact mem_walkBox_of_cellWinding_ne_zero γ (h.symm ▸ hm)

/-- Tight-box evaluation formula for `sectorArea γ m` (`m ≠ 0`). -/
theorem sectorArea_eq_card_filter_of_box {n : ℕ} (γ : ClosedSquareWalk n)
    {xmin xmax ymin ymax : ℤ}
    (hbox : ∀ t : Fin (n + 1), xmin ≤ γ.1.vertex t 0 ∧ γ.1.vertex t 0 ≤ xmax ∧
      ymin ≤ γ.1.vertex t 1 ∧ γ.1.vertex t 1 ≤ ymax)
    {m : ℤ} (hm : m ≠ 0) :
    sectorArea γ m =
      #{c ∈ Finset.Icc xmin xmax ×ˢ Finset.Icc ymin ymax | cellWinding γ c = m} := by
  rw [sectorArea_def]
  congr 1
  ext c
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨_, hc⟩
    refine ⟨?_, hc⟩
    by_contra hnot
    exact hm (hc.symm.trans (cellWinding_eq_zero_of_not_mem_box γ hbox hnot))
  · rintro ⟨_, hc⟩
    exact ⟨mem_walkBox_of_cellWinding_ne_zero γ (hc.symm ▸ hm), hc⟩

private theorem card_Icc_filter_lt (n : ℕ) {x : ℤ} (hhi : x ≤ n) :
    ((Finset.Icc (-(n : ℤ)) n).filter (fun cx ↦ cx < x)).card = (x + n).toNat := by
  have hfilt : (Finset.Icc (-(n : ℤ)) n).filter (fun cx ↦ cx < x) =
      Finset.Icc (-(n : ℤ)) (x - 1) := by
    ext cx; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfilt, Int.card_Icc]
  congr 1; omega

/-- **Discrete Stokes theorem**: the sum of winding numbers over all cells equals the discrete
line integral `walkSignedArea γ.toSquareWalk = ∑ x_i Δy_i`. -/
theorem sum_cellWinding_eq_walkSignedArea {n : ℕ} (γ : ClosedSquareWalk n) :
    ∑ c ∈ walkBox n, cellWinding γ c = walkSignedArea γ.toSquareWalk := by
  simp_rw [cellWinding_def]
  rw [Finset.sum_comm]
  have hstep : ∀ i : Fin n,
      (∑ c ∈ walkBox n,
        if c.1 < γ.1.vertex i.castSucc 0 then
          if γ.1.stepVec i = ![0, 1] ∧ γ.1.vertex i.castSucc 1 = c.2 then (1 : ℤ)
          else if γ.1.stepVec i = ![0, -1] ∧ γ.1.vertex i.succ 1 = c.2 then -1
          else 0
        else 0) = (γ.1.vertex i.castSucc 0 + n) * γ.1.stepVec i 1 := by
    intro i
    have hx := squareWalk_vertex_bounds γ.toSquareWalk i.castSucc 0
    have hy0 := squareWalk_vertex_bounds γ.toSquareWalk i.castSucc 1
    have hy1 := squareWalk_vertex_bounds γ.toSquareWalk i.succ 1
    simp only [ClosedSquareWalk.toSquareWalk_val] at hx hy0 hy1
    rw [walkBox_def, Finset.sum_product]
    rcases mem_squareStepSet_iff.mp (γ.1.stepVec_mem i) with hs | hs | hs | hs
    · have h1 : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 1] := by decide
      have h2 : (![1, 0] : Fin 2 → ℤ) ≠ ![0, -1] := by decide
      simp [hs, h1, h2]
    · have h1 : (![-1, 0] : Fin 2 → ℤ) ≠ ![0, 1] := by decide
      have h2 : (![-1, 0] : Fin 2 → ℤ) ≠ ![0, -1] := by decide
      simp [hs, h1, h2]
    · have h2 : (![0, 1] : Fin 2 → ℤ) ≠ ![0, -1] := by decide
      simp only [hs, true_and, h2, false_and, ↓reduceIte, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one]
      have hinner : ∀ cx : ℤ,
          (∑ cy ∈ Finset.Icc (-(n : ℤ)) n,
            if cx < γ.1.vertex i.castSucc 0 then
              if γ.1.vertex i.castSucc 1 = cy then (1 : ℤ) else 0
            else 0) = if cx < γ.1.vertex i.castSucc 0 then 1 else 0 := by
        intro cx
        by_cases hlt : cx < γ.1.vertex i.castSucc 0
        · simp [hlt, Finset.sum_ite_eq, Finset.mem_Icc, hy0.1, hy0.2]
        · simp [hlt]
      simp_rw [hinner, Finset.sum_boole, card_Icc_filter_lt n hx.2]
      omega
    · have h1 : (![0, -1] : Fin 2 → ℤ) ≠ ![0, 1] := by decide
      simp only [hs, h1, false_and, true_and, ↓reduceIte, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_neg, mul_one]
      have hinner : ∀ cx : ℤ,
          (∑ cy ∈ Finset.Icc (-(n : ℤ)) n,
            if cx < γ.1.vertex i.castSucc 0 then
              if γ.1.vertex i.succ 1 = cy then (-1 : ℤ) else 0
            else 0) = if cx < γ.1.vertex i.castSucc 0 then -1 else 0 := by
        intro cx
        by_cases hlt : cx < γ.1.vertex i.castSucc 0
        · simp [hlt, Finset.sum_ite_eq, Finset.mem_Icc, hy1.1, hy1.2]
        · simp [hlt]
      simp_rw [hinner]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        card_Icc_filter_lt n hx.2]
      omega
  simp_rw [hstep, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdy : ∑ i : Fin n, γ.1.stepVec i 1 = 0 := by
    have hlast := congrFun (squareWalk_last_eq_sum γ.toSquareWalk) 1
    rw [ClosedSquareWalk.toSquareWalk_val, γ.2.2, Finset.sum_apply] at hlast
    exact hlast.symm
  rw [hdy, mul_zero, add_zero, walkSignedArea_def, ClosedSquareWalk.toSquareWalk_val]

/-- Every cell winding number of a length-`n` closed walk lies in `[-n, n]`. -/
theorem cellWinding_mem_Icc {n : ℕ} (γ : ClosedSquareWalk n) (c : ℤ × ℤ) :
    cellWinding γ c ∈ Finset.Icc (-(n : ℤ)) n := by
  rw [Finset.mem_Icc, cellWinding_def]
  have h1 : ∀ i : Fin n,
      (-1 : ℤ) ≤
        (if c.1 < γ.1.vertex i.castSucc 0 then
          if γ.1.stepVec i = ![0, 1] ∧ γ.1.vertex i.castSucc 1 = c.2 then 1
          else if γ.1.stepVec i = ![0, -1] ∧ γ.1.vertex i.succ 1 = c.2 then -1
          else 0
        else 0) ∧
        (if c.1 < γ.1.vertex i.castSucc 0 then
          if γ.1.stepVec i = ![0, 1] ∧ γ.1.vertex i.castSucc 1 = c.2 then 1
          else if γ.1.stepVec i = ![0, -1] ∧ γ.1.vertex i.succ 1 = c.2 then -1
          else 0
        else 0) ≤ 1 := by
    intro i; split_ifs <;> omega
  constructor
  · calc (-(n : ℤ)) = ∑ _i : Fin n, (-1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (h1 i).1
  · calc _ ≤ ∑ _i : Fin n, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ (h1 i).2
      _ = n := by simp

/-- **Winding-sector decomposition of algebraic area** (`A = ∑ m * S_m`,
`OuvryPolychronakos.tex:80`). -/
theorem walkSignedArea_eq_sum_sectorArea {n : ℕ} (γ : ClosedSquareWalk n) :
    walkSignedArea γ.toSquareWalk =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) n, m * (sectorArea γ m : ℤ) := by
  rw [← sum_cellWinding_eq_walkSignedArea]
  rw [← Finset.sum_fiberwise_of_maps_to (fun c _ ↦ cellWinding_mem_Icc γ c)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sectorArea_def]
  trans ∑ _c ∈ (walkBox n).filter (fun c ↦ cellWinding γ c = m), m
  · exact Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
  · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Embed a `ClosedSquareWalk n` as a planar `Polygon (EuclideanSpace ℝ (Fin 2)) n`. -/
noncomputable def ClosedSquareWalk.toPolygon {n : ℕ} (γ : ClosedSquareWalk n) :
    Polygon (EuclideanSpace ℝ (Fin 2)) n :=
  ⟨fun i ↦ WithLp.toLp 2 (fun a : Fin 2 ↦ (γ.1.vertex i.castSucc a : ℝ))⟩

/-- Definitional vertex formula for `ClosedSquareWalk.toPolygon`. -/
theorem ClosedSquareWalk.toPolygon_def {n : ℕ} (γ : ClosedSquareWalk n) :
    γ.toPolygon = ⟨fun i ↦ WithLp.toLp 2 (fun a : Fin 2 ↦ (γ.1.vertex i.castSucc a : ℝ))⟩ := by
  rfl

/-- Coordinate evaluation of `ClosedSquareWalk.toPolygon`. -/
@[simp, grind =] theorem ClosedSquareWalk.toPolygon_apply {n : ℕ} (γ : ClosedSquareWalk n)
    (i : Fin n) (a : Fin 2) :
    γ.toPolygon i a = (γ.1.vertex i.castSucc a : ℝ) := by rfl

/-- Compatibility between `Polygon.signedArea` (canonical Euclidean planar signed area) and the
discrete algebraic area `walkSignedArea`. -/
theorem signedArea_toPolygon_eq_walkSignedArea {n : ℕ} (γ : ClosedSquareWalk n) :
    γ.toPolygon.signedArea EuclideanGeometry.stdPlaneOrientation =
      (walkSignedArea γ.toSquareWalk : ℝ) := by
  rw [Polygon.signedArea_stdPlaneOrientation_eq_trapezoid, walkSignedArea_def,
    ClosedSquareWalk.toSquareWalk_val, Int.cast_sum]
  have hrot : ∀ i : Fin n, ∀ a : Fin 2,
      γ.toPolygon (finRotate n i) a = (γ.1.vertex i.succ a : ℝ) := by
    intro i a
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      by_cases hi : i = Fin.last m
      · subst hi
        rw [finRotate_last, ClosedSquareWalk.toPolygon_apply, Fin.succ_last,
          show (0 : Fin (m + 1)).castSucc = 0 from Fin.ext rfl, γ.2.1, γ.2.2]
      · have hlt : i.val < m :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦ hi (Fin.ext h)
        have hrot' : finRotate (m + 1) i = ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ :=
          finRotate_of_lt hlt
        rw [hrot', ClosedSquareWalk.toPolygon_apply]
        rfl
  have hterm : ∀ i : Fin n,
      (γ.toPolygon i 0 + γ.toPolygon (finRotate n i) 0) *
        (γ.toPolygon (finRotate n i) 1 - γ.toPolygon i 1) =
        2 * ((γ.1.vertex i.castSucc 0 * γ.1.stepVec i 1 : ℤ) : ℝ) := by
    intro i
    rw [hrot i 0, hrot i 1, ClosedSquareWalk.toPolygon_apply, ClosedSquareWalk.toPolygon_apply]
    have hv0 := congrFun (γ.1.vertex_succ_eq_add_stepVec i) 0
    have hv1 := congrFun (γ.1.vertex_succ_eq_add_stepVec i) 1
    simp only [Pi.add_apply] at hv0 hv1
    rcases mem_squareStepSet_iff.mp (γ.1.stepVec_mem i) with hs | hs | hs | hs <;>
      (rw [hs] at hv0 hv1 ⊢; simp [hv0, hv1])
    all_goals ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Number `C_n(A)` of closed square-lattice walks of length `n` with algebraic area `A`. -/
def squareAreaCount (n : ℕ) (A : ℤ) : ℕ :=
  #{γ : ClosedSquareWalk n | walkSignedArea γ.toSquareWalk = A}

/-- Definitional expansion of `squareAreaCount`. -/
theorem squareAreaCount_def (n : ℕ) (A : ℤ) :
    squareAreaCount n A = #{γ : ClosedSquareWalk n | walkSignedArea γ.toSquareWalk = A} := by rfl

/-- The algebraic area of any length-`n` square walk lies in `[-(n^2), n^2]`. -/
theorem walkSignedArea_mem_Icc {n : ℕ} (γ : SquareWalk n) :
    walkSignedArea γ ∈ Finset.Icc (-((n : ℤ) ^ 2)) ((n : ℤ) ^ 2) := by
  rw [Finset.mem_Icc, walkSignedArea_def]
  have hterm : ∀ i : Fin n, -(n : ℤ) ≤ γ.1.vertex i.castSucc 0 * γ.1.stepVec i 1 ∧
      γ.1.vertex i.castSucc 0 * γ.1.stepVec i 1 ≤ n := by
    intro i
    have hx := squareWalk_vertex_bounds γ i.castSucc 0
    rcases mem_squareStepSet_iff.mp (γ.1.stepVec_mem i) with hs | hs | hs | hs <;>
      (rw [hs]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega)
  constructor
  · calc (-((n : ℤ) ^ 2)) = ∑ _i : Fin n, (-(n : ℤ)) := by simp [sq]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (hterm i).1
  · calc _ ≤ ∑ _i : Fin n, (n : ℤ) := Finset.sum_le_sum fun i _ ↦ (hterm i).2
      _ = (n : ℤ) ^ 2 := by simp [sq]

/-- For `|A| > n^2`, no closed square walk of length `n` has signed area `A`. -/
theorem squareAreaCount_eq_zero_of_not_mem_Icc {n : ℕ} {A : ℤ}
    (hA : A ∉ Finset.Icc (-((n : ℤ) ^ 2)) ((n : ℤ) ^ 2)) :
    squareAreaCount n A = 0 := by
  rw [squareAreaCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro γ _ heq
  exact hA (heq ▸ walkSignedArea_mem_Icc γ.toSquareWalk)

/-- Summing `squareAreaCount n A` over `A ∈ [-n^2, n^2]` recovers all closed walks of length `n`. -/
theorem sum_squareAreaCount (n : ℕ) :
    ∑ A ∈ Finset.Icc (-((n : ℤ) ^ 2)) ((n : ℤ) ^ 2), squareAreaCount n A =
      Fintype.card (ClosedSquareWalk n) := by
  classical
  simp_rw [squareAreaCount_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext γ
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨walkSignedArea γ.toSquareWalk, walkSignedArea_mem_Icc γ.toSquareWalk, rfl⟩
  · intro A _ B _ hAB
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro γ hA hB
    exact hAB ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)

/-- Summing `squareAreaCount (2 * n) A` over all admissible areas yields `((2 * n).choose n) ^ 2`.
-/
theorem sum_squareAreaCount_even (n : ℕ) :
    ∑ A ∈ Finset.Icc (-(((2 * n : ℕ) : ℤ) ^ 2)) (((2 * n : ℕ) : ℤ) ^ 2),
      squareAreaCount (2 * n) A = ((2 * n).choose n) ^ 2 := by
  rw [sum_squareAreaCount, card_closedSquareWalk_even]

private theorem squareWalk_stepVec_coord_zero {n : ℕ} (γ : SquareWalk n) (i : Fin n) :
    γ.1.stepVec i 0 = (if γ.1.stepVec i = ![1, 0] then (1 : ℤ) else 0) -
        (if γ.1.stepVec i = ![-1, 0] then 1 else 0) := by
  rcases mem_squareStepSet_iff.mp (γ.1.stepVec_mem i) with hs | hs | hs | hs <;> (rw [hs]; decide)

private theorem squareWalk_stepVec_coord_one {n : ℕ} (γ : SquareWalk n) (i : Fin n) :
    γ.1.stepVec i 1 = (if γ.1.stepVec i = ![0, 1] then (1 : ℤ) else 0) -
        (if γ.1.stepVec i = ![0, -1] then 1 else 0) := by
  rcases mem_squareStepSet_iff.mp (γ.1.stepVec_mem i) with hs | hs | hs | hs <;> (rw [hs]; decide)

private theorem closedSquareWalk_sum_stepVec_coord {n : ℕ} (γ : ClosedSquareWalk n)
    (a : Fin 2) : ∑ i : Fin n, γ.1.stepVec i a = 0 := by
  have h := congrFun (squareWalk_last_eq_sum γ.toSquareWalk) a
  rw [ClosedSquareWalk.toSquareWalk_val, γ.2.2, Finset.sum_apply] at h; exact h.symm

private theorem closedSquareWalk_step_counts {n : ℕ} (γ : ClosedSquareWalk n) :
    let hPos := #{i : Fin n | γ.1.stepVec i = ![1, 0]}
    let hNeg := #{i : Fin n | γ.1.stepVec i = ![-1, 0]}
    let vPos := #{i : Fin n | γ.1.stepVec i = ![0, 1]}
    let vNeg := #{i : Fin n | γ.1.stepVec i = ![0, -1]}
    hPos = hNeg ∧ vPos = vNeg ∧ 2 * hPos + 2 * vPos = n := by
  intro hPos hNeg vPos vNeg
  have hx : (hPos : ℤ) - (hNeg : ℤ) = 0 := by
    have h0 : ∀ i : Fin n, γ.1.stepVec i 0 =
        (if γ.1.stepVec i = ![1, 0] then (1 : ℤ) else 0) -
          (if γ.1.stepVec i = ![-1, 0] then 1 else 0) :=
      fun i ↦ squareWalk_stepVec_coord_zero γ.toSquareWalk i
    rw [← closedSquareWalk_sum_stepVec_coord γ 0]; symm
    simp_rw [h0, Finset.sum_sub_distrib, Finset.sum_boole]; rfl
  have hy : (vPos : ℤ) - (vNeg : ℤ) = 0 := by
    have h1 : ∀ i : Fin n, γ.1.stepVec i 1 =
        (if γ.1.stepVec i = ![0, 1] then (1 : ℤ) else 0) -
          (if γ.1.stepVec i = ![0, -1] then 1 else 0) :=
      fun i ↦ squareWalk_stepVec_coord_one γ.toSquareWalk i
    rw [← closedSquareWalk_sum_stepVec_coord γ 1]; symm
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_boole]; rfl
  have htot : n = hPos + hNeg + vPos + vNeg := by
    calc n = ∑ _i : Fin n, (1 : ℕ) := by simp
      _ = ∑ i : Fin n, ((if γ.1.stepVec i = ![1, 0] then 1 else 0) +
            (if γ.1.stepVec i = ![-1, 0] then 1 else 0) +
            (if γ.1.stepVec i = ![0, 1] then 1 else 0) +
            (if γ.1.stepVec i = ![0, -1] then 1 else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rcases mem_squareStepSet_iff.mp (γ.1.stepVec_mem i) with hs | hs | hs | hs <;>
              (rw [hs]; decide)
      _ = hPos + hNeg + vPos + vNeg := by simp_rw [Finset.sum_add_distrib, Finset.sum_boole]; rfl
  omega

private theorem closedSquareWalk_vertex_zero_sub_le_of_le {n : ℕ} (γ : ClosedSquareWalk n)
    {t₁ t₂ : Fin (n + 1)} (ht : t₁.val ≤ t₂.val) :
    |γ.1.vertex t₂ 0 - γ.1.vertex t₁ 0| ≤ (#{i : Fin n | γ.1.stepVec i = ![1, 0]} : ℤ) := by
  let A₁ := Finset.univ.filter fun j : Fin n ↦ j.val < t₁.val
  let I := Finset.univ.filter fun j : Fin n ↦ t₁.val ≤ j.val ∧ j.val < t₂.val
  have hdisj : Disjoint A₁ I := Finset.disjoint_left.mpr fun j h1 hI ↦ by
    simp only [A₁, I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hI; omega
  have hunion : A₁ ∪ I = Finset.univ.filter fun j : Fin n ↦ j.val < t₂.val := by
    ext j; simp only [A₁, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hv (t : Fin (n + 1)) : γ.1.vertex t 0 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t.val), γ.1.stepVec j 0 := by
    have h := congrFun (squareWalk_vertex_eq_sum γ.toSquareWalk t) 0
    rw [ClosedSquareWalk.toSquareWalk_val, Finset.sum_apply] at h; exact h
  have h0 : ∀ j : Fin n, γ.1.stepVec j 0 =
      (if γ.1.stepVec j = ![1, 0] then (1 : ℤ) else 0) -
        (if γ.1.stepVec j = ![-1, 0] then 1 else 0) :=
    fun j ↦ squareWalk_stepVec_coord_zero γ.toSquareWalk j
  have hdiff : γ.1.vertex t₂ 0 - γ.1.vertex t₁ 0 =
      ((I.filter fun j ↦ γ.1.stepVec j = ![1, 0]).card : ℤ) -
        ((I.filter fun j ↦ γ.1.stepVec j = ![-1, 0]).card : ℤ) := by
    rw [hv t₂, ← hunion, Finset.sum_union hdisj, hv t₁, add_sub_cancel_left]
    simp_rw [h0, Finset.sum_sub_distrib, Finset.sum_boole]
  have hR := Int.ofNat_le.mpr (Finset.card_le_card
    (Finset.filter_subset_filter (fun j ↦ γ.1.stepVec j = ![1, 0]) (Finset.subset_univ I)))
  have hL := Int.ofNat_le.mpr (Finset.card_le_card
    (Finset.filter_subset_filter (fun j ↦ γ.1.stepVec j = ![-1, 0]) (Finset.subset_univ I)))
  have hbal : (#{j : Fin n | γ.1.stepVec j = ![1, 0]} : ℤ) =
      (#{j : Fin n | γ.1.stepVec j = ![-1, 0]} : ℤ) :=
    congrArg Nat.cast (closedSquareWalk_step_counts γ).1
  rw [hdiff, abs_le]; omega

private theorem closedSquareWalk_abs_vertex_zero_sub_le {n : ℕ} (γ : ClosedSquareWalk n)
    (t₁ t₂ : Fin (n + 1)) :
    |γ.1.vertex t₂ 0 - γ.1.vertex t₁ 0| ≤ (#{i : Fin n | γ.1.stepVec i = ![1, 0]} : ℤ) := by
  rcases le_total t₁.val t₂.val with ht | ht
  · exact closedSquareWalk_vertex_zero_sub_le_of_le γ ht
  · rw [abs_sub_comm]; exact closedSquareWalk_vertex_zero_sub_le_of_le γ ht

/-- Sharp isoperimetric signed-area bound for closed square-lattice walks
(`OuvryPolychronakos.tex:142, 147`): every closed `n`-step square walk satisfies
`|walkSignedArea γ.toSquareWalk| ≤ ⌊n ^ 2 / 16⌋`. -/
theorem walkSignedArea_closed_abs_le_div_sixteen {n : ℕ} (γ : ClosedSquareWalk n) :
    |walkSignedArea γ.toSquareWalk| ≤ ((n ^ 2 / 16 : ℕ) : ℤ) := by
  let sR := Finset.univ.filter fun i : Fin n ↦ γ.1.stepVec i = ![1, 0]
  let sU := Finset.univ.filter fun i : Fin n ↦ γ.1.stepVec i = ![0, 1]
  let sD := Finset.univ.filter fun i : Fin n ↦ γ.1.stepVec i = ![0, -1]
  obtain ⟨_, hUD, hn⟩ := closedSquareWalk_step_counts γ
  change sU.card = sD.card at hUD; change 2 * sR.card + 2 * sU.card = n at hn
  have hterm : ∀ i : Fin n, γ.1.vertex i.castSucc 0 * γ.1.stepVec i 1 =
      (if γ.1.stepVec i = ![0, 1] then γ.1.vertex i.castSucc 0 else 0) -
        (if γ.1.stepVec i = ![0, -1] then γ.1.vertex i.castSucc 0 else 0) := fun i ↦ by
    have h1 := squareWalk_stepVec_coord_one γ.toSquareWalk i
    rw [ClosedSquareWalk.toSquareWalk_val] at h1
    rw [h1, mul_sub, mul_ite, mul_ite, mul_one, mul_zero]
  have harea : walkSignedArea γ.toSquareWalk =
      (∑ i ∈ sU, γ.1.vertex i.castSucc 0) - (∑ i ∈ sD, γ.1.vertex i.castSucc 0) := by
    rw [walkSignedArea_def, ClosedSquareWalk.toSquareWalk_val]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]; rfl
  let xs : Finset ℤ := Finset.univ.image fun t : Fin (n + 1) ↦ γ.1.vertex t 0
  have hxs : xs.Nonempty := ⟨γ.1.vertex 0 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let xmin : ℤ := xs.min' hxs; let xmax : ℤ := xs.max' hxs
  obtain ⟨tmin, _, htmin⟩ := Finset.mem_image.mp (xs.min'_mem hxs)
  obtain ⟨tmax, _, htmax⟩ := Finset.mem_image.mp (xs.max'_mem hxs)
  have hspan : xmax - xmin ≤ (sR.card : ℤ) := by
    have hdiff := closedSquareWalk_abs_vertex_zero_sub_le γ tmin tmax
    rw [htmin, htmax] at hdiff; exact (abs_le.mp hdiff).2
  have hbox : ∀ t : Fin (n + 1), xmin ≤ γ.1.vertex t 0 ∧ γ.1.vertex t 0 ≤ xmax := fun t ↦
    ⟨xs.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)),
     xs.le_max' _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩
  have hbd : ∀ s : Finset (Fin n), (s.card : ℤ) * xmin ≤ ∑ i ∈ s, γ.1.vertex i.castSucc 0 ∧
      ∑ i ∈ s, γ.1.vertex i.castSucc 0 ≤ (s.card : ℤ) * xmax := fun s ↦
    ⟨by calc (s.card : ℤ) * xmin = ∑ _i ∈ s, xmin := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (hbox i.castSucc).1,
     by calc _ ≤ ∑ _i ∈ s, xmax := Finset.sum_le_sum fun i _ ↦ (hbox i.castSucc).2
          _ = (s.card : ℤ) * xmax := by rw [Finset.sum_const, nsmul_eq_mul]⟩
  obtain ⟨hU_lo, hU_hi⟩ := hbd sU; obtain ⟨hD_lo, hD_hi⟩ := hbd sD; rw [← hUD] at hD_lo hD_hi
  have hprod : |walkSignedArea γ.toSquareWalk| ≤ (sU.card : ℤ) * (sR.card : ℤ) := by
    have hmul : (sU.card : ℤ) * xmax - (sU.card : ℤ) * xmin ≤ (sU.card : ℤ) * (sR.card : ℤ) := by
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hspan (Nat.cast_nonneg _)
    rw [abs_le, harea]; constructor <;> linarith
  have h16 : 16 * (sU.card * sR.card) ≤ n ^ 2 := by
    have hnZ : (2 : ℤ) * (sR.card : ℤ) + 2 * (sU.card : ℤ) = n := by exact_mod_cast hn
    have hsq := mul_self_nonneg ((sR.card : ℤ) - (sU.card : ℤ))
    have hZ : 16 * ((sU.card : ℤ) * (sR.card : ℤ)) ≤ (n : ℤ) ^ 2 := by
      linarith [show (n : ℤ) ^ 2 - 16 * ((sU.card : ℤ) * (sR.card : ℤ)) =
        4 * (((sR.card : ℤ) - (sU.card : ℤ)) * ((sR.card : ℤ) - (sU.card : ℤ))) by
        rw [← hnZ]; ring]
    exact Int.ofNat_le.mp (by push_cast; exact hZ)
  have hdiv : sU.card * sR.card ≤ n ^ 2 / 16 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr (by rw [mul_comm]; exact h16)
  calc |walkSignedArea γ.toSquareWalk| ≤ (sU.card : ℤ) * (sR.card : ℤ) := hprod
    _ = ((sU.card * sR.card : ℕ) : ℤ) := (Nat.cast_mul _ _).symm
    _ ≤ ((n ^ 2 / 16 : ℕ) : ℤ) := Int.ofNat_le.mpr hdiv

/-- The algebraic area of every length-`n` closed square walk lies in
`[-⌊n^2 / 16⌋, ⌊n^2 / 16⌋]` (`OuvryPolychronakos.tex:142, 147`). -/
theorem walkSignedArea_closed_mem_Icc_div_sixteen {n : ℕ} (γ : ClosedSquareWalk n) :
    walkSignedArea γ.toSquareWalk ∈
      Finset.Icc (-((n ^ 2 / 16 : ℕ) : ℤ)) ((n ^ 2 / 16 : ℕ) : ℤ) :=
  Finset.mem_Icc.mpr (abs_le.mp (walkSignedArea_closed_abs_le_div_sixteen γ))

/-- For `|A| > ⌊n^2 / 16⌋`, no closed square walk of length `n` has signed area `A`
(`OuvryPolychronakos.tex:142, 147`). -/
theorem squareAreaCount_eq_zero_of_not_mem_Icc_div_sixteen {n : ℕ} {A : ℤ}
    (hA : A ∉ Finset.Icc (-((n ^ 2 / 16 : ℕ) : ℤ)) ((n ^ 2 / 16 : ℕ) : ℤ)) :
    squareAreaCount n A = 0 := by
  rw [squareAreaCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun γ _ heq ↦ hA (heq ▸ walkSignedArea_closed_mem_Icc_div_sixteen γ)

/-- Summing `squareAreaCount n A` over `A ∈ [-⌊n^2 / 16⌋, ⌊n^2 / 16⌋]` recovers all closed walks
of length `n`. -/
theorem sum_squareAreaCount_div_sixteen (n : ℕ) :
    ∑ A ∈ Finset.Icc (-((n ^ 2 / 16 : ℕ) : ℤ)) ((n ^ 2 / 16 : ℕ) : ℤ),
      squareAreaCount n A = Fintype.card (ClosedSquareWalk n) := by
  rw [← sum_squareAreaCount]
  refine Finset.sum_subset ?_ fun A _ hA ↦ squareAreaCount_eq_zero_of_not_mem_Icc_div_sixteen hA
  intro A hA
  have hle : ((n ^ 2 / 16 : ℕ) : ℤ) ≤ (n : ℤ) ^ 2 := by
    exact_mod_cast Nat.div_le_self (n ^ 2) 16
  rw [Finset.mem_Icc] at hA ⊢; omega

/-- Summing `squareAreaCount (2 * n) A` over `[-⌊(2 * n)^2 / 16⌋, ⌊(2 * n)^2 / 16⌋]` yields
`((2 * n).choose n) ^ 2`. -/
theorem sum_squareAreaCount_even_div_sixteen (n : ℕ) :
    ∑ A ∈ Finset.Icc (-(((2 * n) ^ 2 / 16 : ℕ) : ℤ)) (((2 * n) ^ 2 / 16 : ℕ) : ℤ),
      squareAreaCount (2 * n) A = ((2 * n).choose n) ^ 2 := by
  rw [sum_squareAreaCount_div_sixteen, card_closedSquareWalk_even]

private def squareLoopVerts (m : ℕ) (t : Fin (4 * m + 1)) : Fin 2 → ℤ :=
  ![min (m : ℤ) (t.val : ℤ) - min (m : ℤ) (max 0 ((t.val : ℤ) - 2 * m)),
    min (m : ℤ) (max 0 ((t.val : ℤ) - m)) - max 0 ((t.val : ℤ) - 3 * m)]

private theorem squareLoopVerts_step (m : ℕ) (i : Fin (4 * m)) :
    squareLoopVerts m i.succ - squareLoopVerts m i.castSucc =
      if i.val < m then ![1, 0]
      else if i.val < 2 * m then ![0, 1]
      else if i.val < 3 * m then ![-1, 0]
      else ![0, -1] := by
  ext a
  simp only [Pi.sub_apply, squareLoopVerts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one]
  by_cases h1 : i.val < m
  · have h1Z : (i.val : ℤ) < m := Int.ofNat_lt.mpr h1
    simp only [h1, ↓reduceIte]; fin_cases a <;> simp <;> omega
  · have h1Z : (m : ℤ) ≤ i.val := by exact_mod_cast Nat.le_of_not_lt h1
    by_cases h2 : i.val < 2 * m
    · have h2Z : (i.val : ℤ) < 2 * m := by exact_mod_cast h2
      simp only [h1, h2, ↓reduceIte]; fin_cases a <;> simp <;> omega
    · have h2Z : 2 * (m : ℤ) ≤ i.val := by exact_mod_cast Nat.le_of_not_lt h2
      by_cases h3 : i.val < 3 * m
      · have h3Z : (i.val : ℤ) < 3 * m := by exact_mod_cast h3
        simp only [h1, h2, h3, ↓reduceIte]; fin_cases a <;> simp <;> omega
      · have h3Z : 3 * (m : ℤ) ≤ i.val := by exact_mod_cast Nat.le_of_not_lt h3
        have hiZ : (i.val : ℤ) < 4 * m := by exact_mod_cast i.isLt
        simp only [h1, h2, h3, ↓reduceIte]; fin_cases a <;> simp <;> omega

/-- Explicit width-`m` closed square loop of length `4 * m` (`m` right, `m` up, `m` left, `m` down),
achieving signed area `m ^ 2 = (4 * m) ^ 2 / 16` (`OuvryPolychronakos.tex:142`). -/
def squareLoopWalk (m : ℕ) : ClosedSquareWalk (4 * m) :=
  ⟨⟨squareLoopVerts m, fun i ↦ by
      rw [squareLoopVerts_step, mem_squareStepSet_iff]; split_ifs <;> simp⟩,
    by ext a; simp only [squareLoopVerts, Fin.val_zero, Nat.cast_zero, Pi.zero_apply]
       fin_cases a <;> simp,
    by ext a; simp only [squareLoopVerts, Fin.val_last, Pi.zero_apply]
       fin_cases a <;> simp <;> omega⟩

/-- Explicit step-vector schedule of `squareLoopWalk m`: `m` right steps `![1, 0]`, `m` up steps
`![0, 1]`, `m` left steps `![-1, 0]`, and `m` down steps `![0, -1]`. -/
theorem squareLoopWalk_stepVec (m : ℕ) (i : Fin (4 * m)) :
    (squareLoopWalk m).1.stepVec i =
      if i.val < m then ![1, 0]
      else if i.val < 2 * m then ![0, 1]
      else if i.val < 3 * m then ![-1, 0]
      else ![0, -1] := by
  rw [LatticeStepPath.stepVec_def]; exact squareLoopVerts_step m i

/-- The width-`m` square loop encloses signed algebraic area `m ^ 2`
(`OuvryPolychronakos.tex:142`). -/
theorem walkSignedArea_squareLoopWalk (m : ℕ) :
    walkSignedArea (squareLoopWalk m).toSquareWalk = (m : ℤ) ^ 2 := by
  have hterm : ∀ i : Fin (4 * m),
      (squareLoopWalk m).1.vertex i.castSucc 0 * (squareLoopWalk m).1.stepVec i 1 =
        if m ≤ i.val ∧ i.val < 2 * m then (m : ℤ) else 0 := fun i ↦ by
    change squareLoopVerts m i.castSucc 0 * (squareLoopWalk m).1.stepVec i 1 = _
    rw [squareLoopWalk_stepVec]
    by_cases h1 : i.val < m
    · have hc : ¬(m ≤ i.val ∧ i.val < 2 * m) := by omega
      simp only [h1, hc, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero]
    · have h1Z : (m : ℤ) ≤ i.val := by exact_mod_cast Nat.le_of_not_lt h1
      by_cases h2 : i.val < 2 * m
      · have h2Z : (i.val : ℤ) < 2 * m := by exact_mod_cast h2
        have hc : m ≤ i.val ∧ i.val < 2 * m := by omega
        have hx : squareLoopVerts m i.castSucc 0 = m := by
          simp only [squareLoopVerts, Matrix.cons_val_zero, Fin.val_castSucc]; omega
        simp only [hc, and_self, h1, ↓reduceIte, hx, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mul_one]
      · by_cases h3 : i.val < 3 * m
        · have hc : ¬(m ≤ i.val ∧ i.val < 2 * m) := by omega
          simp only [hc, ↓reduceIte]
          simp only [h1, h2, h3, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero]
        · have h3Z : 3 * (m : ℤ) ≤ i.val := by exact_mod_cast Nat.le_of_not_lt h3
          have hc : ¬(m ≤ i.val ∧ i.val < 2 * m) := by omega
          have hx : squareLoopVerts m i.castSucc 0 = 0 := by
            simp only [squareLoopVerts, Matrix.cons_val_zero, Fin.val_castSucc]; omega
          simp only [hc, hx, ↓reduceIte, zero_mul]
  rw [walkSignedArea_def, ClosedSquareWalk.toSquareWalk_val]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun i : Fin (4 * m) ↦ m ≤ i.val ∧ i.val < 2 * m).card = m := by
    refine (Finset.card_bij (fun (j : Fin m) _ ↦ (⟨m + j.val, by omega⟩ : Fin (4 * m)))
      ?_ ?_ ?_).symm.trans (Finset.card_univ.trans (Fintype.card_fin m))
    · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro j₁ _ j₂ _ h; exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  rw [hcard, sq]

/-- The width-`m` square loop witnesses `0 < squareAreaCount (4 * m) ((m : ℤ) ^ 2)`. -/
theorem squareAreaCount_four_mul_sq_pos (m : ℕ) : 0 < squareAreaCount (4 * m) ((m : ℤ) ^ 2) := by
  rw [squareAreaCount_def, Finset.card_pos]
  exact ⟨squareLoopWalk m, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    walkSignedArea_squareLoopWalk m⟩⟩

/-- For `N = 4 * m`, `squareLoopWalk m` attains the exact upper bound `N ^ 2 / 16 = m ^ 2`. -/
theorem walkSignedArea_squareLoopWalk_eq_bound (m : ℕ) :
    walkSignedArea (squareLoopWalk m).toSquareWalk = (((4 * m) ^ 2 / 16 : ℕ) : ℤ) := by
  rw [walkSignedArea_squareLoopWalk, show (4 * m) ^ 2 = 16 * m ^ 2 by ring,
    Nat.mul_div_cancel_left _ (by decide), Nat.cast_pow]

/-- Reflection of a closed square walk across the vertical axis `(x, y) ↦ (-x, y)`. -/
def reflectXWalk {n : ℕ} (γ : ClosedSquareWalk n) : ClosedSquareWalk n :=
  ⟨⟨fun t a ↦ if a = 0 then -γ.1.vertex t 0 else γ.1.vertex t 1, fun i ↦ by
    have hdiff : (fun a : Fin 2 ↦ (if a = 0 then -γ.1.vertex i.succ 0 else γ.1.vertex i.succ 1) -
        (if a = 0 then -γ.1.vertex i.castSucc 0 else γ.1.vertex i.castSucc 1)) =
        ![-(γ.1.stepVec i 0), γ.1.stepVec i 1] := by
      ext a; fin_cases a <;> simp [LatticeStepPath.stepVec_def]; ring
    change (fun a : Fin 2 ↦ (if a = 0 then -γ.1.vertex i.succ 0 else γ.1.vertex i.succ 1) -
        (if a = 0 then -γ.1.vertex i.castSucc 0 else γ.1.vertex i.castSucc 1)) ∈ squareStepSet
    rw [hdiff]
    rcases mem_squareStepSet_iff.mp (γ.1.stepVec_mem i) with hs | hs | hs | hs <;>
      (rw [hs]; simp)⟩,
    by ext a; fin_cases a <;> simp [γ.2.1],
    by ext a; fin_cases a <;> simp [γ.2.2]⟩

/-- Reflecting twice returns the original walk. -/
@[simp] theorem reflectXWalk_involutive {n : ℕ} (γ : ClosedSquareWalk n) :
    reflectXWalk (reflectXWalk γ) = γ := by
  apply Subtype.ext; ext t a; fin_cases a <;> simp [reflectXWalk]

/-- Reflecting across the vertical axis negates the signed algebraic area. -/
@[simp] theorem walkSignedArea_reflectXWalk {n : ℕ} (γ : ClosedSquareWalk n) :
    walkSignedArea (reflectXWalk γ).toSquareWalk = -walkSignedArea γ.toSquareWalk := by
  rw [walkSignedArea_def, walkSignedArea_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  simp only [ClosedSquareWalk.toSquareWalk_val, reflectXWalk, LatticeStepPath.stepVec_def,
    Pi.sub_apply, ↓reduceIte, h01]
  ring

/-- Area reflection symmetry `C_n(-A) = C_n(A)`. -/
theorem squareAreaCount_neg (n : ℕ) (A : ℤ) :
    squareAreaCount n (-A) = squareAreaCount n A := by
  rw [squareAreaCount_def, squareAreaCount_def]
  refine Finset.card_bij (fun γ _ ↦ reflectXWalk γ) ?_ ?_ ?_
  · intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    rw [walkSignedArea_reflectXWalk, hγ, neg_neg]
  · intro γ₁ _ γ₂ _ h
    have := congrArg reflectXWalk h
    simpa using this
  · intro γ hγ
    refine ⟨reflectXWalk γ, ?_, reflectXWalk_involutive γ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    rw [walkSignedArea_reflectXWalk, hγ]

/-! ### 3. Figure 1 Witness (`fig2bis.pdf`, `n = 36`, `A = 16`) -/

/-- Explicit vertex table of the 36-step closed square walk depicted in Figure 1 (`fig2bis.pdf`),
starting and ending at the red bullet placed at `(0, 0)`. -/
private def fig1Verts (t : Fin 37) : Fin 2 → ℤ :=
  match t.val with
  | 0  => ![0, 0]   | 1  => ![0, -1]  | 2  => ![0, -2]  | 3  => ![0, -3]
  | 4  => ![0, -4]  | 5  => ![-1, -4] | 6  => ![-1, -3] | 7  => ![0, -3]
  | 8  => ![1, -3]  | 9  => ![2, -3]  | 10 => ![3, -3]  | 11 => ![4, -3]
  | 12 => ![5, -3]  | 13 => ![5, -2]  | 14 => ![5, -1]  | 15 => ![5, 0]
  | 16 => ![4, 0]   | 17 => ![3, 0]   | 18 => ![2, 0]   | 19 => ![2, -1]
  | 20 => ![2, -2]  | 21 => ![1, -2]  | 22 => ![1, -1]  | 23 => ![2, -1]
  | 24 => ![3, -1]  | 25 => ![4, -1]  | 26 => ![4, 0]   | 27 => ![3, 0]
  | 28 => ![3, 1]   | 29 => ![2, 1]   | 30 => ![1, 1]   | 31 => ![1, 0]
  | 32 => ![0, 0]   | 33 => ![-1, 0]  | 34 => ![-1, 1]  | 35 => ![0, 1]
  | _  => ![0, 0]

/-- The 36-step closed square-lattice walk from Figure 1 (`fig2bis.pdf`). -/
def fig1Walk : ClosedSquareWalk 36 :=
  ⟨⟨fig1Verts, fun i ↦ by fin_cases i <;> rw [mem_squareStepSet_iff] <;> decide⟩,
    by decide, by decide⟩

private theorem fig1Walk_box (t : Fin 37) :
    -1 ≤ fig1Walk.1.vertex t 0 ∧ fig1Walk.1.vertex t 0 ≤ 5 ∧
      -4 ≤ fig1Walk.1.vertex t 1 ∧ fig1Walk.1.vertex t 1 ≤ 1 := by
  fin_cases t <;> decide

/-- The Figure 1 walk encloses algebraic area `16`. -/
theorem walkSignedArea_fig1Walk : walkSignedArea fig1Walk.toSquareWalk = 16 := by
  rw [walkSignedArea_def]; decide

/-- The `+2`-winding sector of Figure 1 consists of `2` unit cells. -/
theorem sectorArea_fig1Walk_two : sectorArea fig1Walk 2 = 2 := by
  rw [sectorArea_eq_card_filter_of_box fig1Walk fig1Walk_box (by omega)]; decide

/-- The `+1`-winding sector of Figure 1 consists of `14` unit cells. -/
theorem sectorArea_fig1Walk_one : sectorArea fig1Walk 1 = 14 := by
  rw [sectorArea_eq_card_filter_of_box fig1Walk fig1Walk_box (by omega)]; decide

/-- The `-1`-winding sectors of Figure 1 consist of `2` unit cells in total. -/
theorem sectorArea_fig1Walk_neg_one : sectorArea fig1Walk (-1) = 2 := by
  rw [sectorArea_eq_card_filter_of_box fig1Walk fig1Walk_box (by omega)]; decide

/-- The interior cell `(1, -2)` of Figure 1 has winding number `0` (cancellation `+1 - 1 = 0`). -/
theorem cellWinding_fig1Walk_interior_zero : cellWinding fig1Walk (1, -2) = 0 := by
  rw [cellWinding_def]; decide

/-! ### 4. Quantum Torus Hopping Formula (``, ``, ``) -/

section QuantumTorusHopping

variable {R : Type*} [CommRing R]

/-- The square-lattice magnetic hopping operator `H = u + u⁻¹ + v + v⁻¹` in `QuantumTorus Q`. -/
noncomputable def squareHopping (Q : Rˣ) : QuantumTorus Q :=
  QuantumTorus.x Q + QuantumTorus.xInv Q + QuantumTorus.y Q + QuantumTorus.yInv Q

/-- Definitional expansion of `squareHopping`. -/
theorem squareHopping_def (Q : Rˣ) :
    squareHopping Q =
      QuantumTorus.x Q + QuantumTorus.xInv Q + QuantumTorus.y Q + QuantumTorus.yInv Q := by rfl

/-- Hopping inverse relations `u u⁻¹ = u⁻¹ u = v v⁻¹ = v⁻¹ v = 1`
(``, `OuvryPolychronakos.tex:115`). -/
theorem x_mul_xInv (Q : Rˣ) : QuantumTorus.x Q * QuantumTorus.xInv Q = 1 :=
  QuantumTorus.x_mul_xInv Q
/-- Hopping inverse relation `u⁻¹ u = 1` (``, `OuvryPolychronakos.tex:115`). -/
theorem xInv_mul_x (Q : Rˣ) : QuantumTorus.xInv Q * QuantumTorus.x Q = 1 :=
  QuantumTorus.xInv_mul_x Q
/-- Hopping inverse relation `v v⁻¹ = 1` (``, `OuvryPolychronakos.tex:115`). -/
theorem y_mul_yInv (Q : Rˣ) : QuantumTorus.y Q * QuantumTorus.yInv Q = 1 :=
  QuantumTorus.y_mul_yInv Q
/-- Hopping inverse relation `v⁻¹ v = 1` (``, `OuvryPolychronakos.tex:115`). -/
theorem yInv_mul_y (Q : Rˣ) : QuantumTorus.yInv Q * QuantumTorus.y Q = 1 :=
  QuantumTorus.yInv_mul_y Q

/-- Fundamental non-commutativity relation `v⁻¹ u⁻¹ v u = Q` (`OuvryPolychronakos.tex:120`),
encoding the unit signed area `1` of an elementary counterclockwise plaquette. -/
theorem yInv_mul_xInv_mul_y_mul_x (Q : Rˣ) :
    QuantumTorus.yInv Q * QuantumTorus.xInv Q * QuantumTorus.y Q * QuantumTorus.x Q =
      (Q : R) • (1 : QuantumTorus Q) := by
  rw [QuantumTorus.y_inv_mul_x_inv, smul_mul_assoc, smul_mul_assoc,
    mul_assoc (QuantumTorus.xInv Q), QuantumTorus.yInv_mul_y, mul_one, QuantumTorus.xInv_mul_x]

/-- Commutation relation `v u = Q u v` (``, `OuvryPolychronakos.tex:125`). -/
theorem y_mul_x (Q : Rˣ) :
    QuantumTorus.y Q * QuantumTorus.x Q = (Q : R) • (QuantumTorus.x Q * QuantumTorus.y Q) :=
  QuantumTorus.y_mul_x Q
/-- Commutation relation `v u⁻¹ = Q⁻¹ u⁻¹ v` (``, `OuvryPolychronakos.tex:125`). -/
theorem y_mul_xInv (Q : Rˣ) :
    QuantumTorus.y Q * QuantumTorus.xInv Q =
      ((Q⁻¹ : Rˣ) : R) • (QuantumTorus.xInv Q * QuantumTorus.y Q) := QuantumTorus.y_mul_x_inv Q
/-- Commutation relation `v⁻¹ u = Q⁻¹ u v⁻¹` (``, `OuvryPolychronakos.tex:125`). -/
theorem yInv_mul_x (Q : Rˣ) :
    QuantumTorus.yInv Q * QuantumTorus.x Q =
      ((Q⁻¹ : Rˣ) : R) • (QuantumTorus.x Q * QuantumTorus.yInv Q) := QuantumTorus.y_inv_mul_x Q
/-- Commutation relation `v⁻¹ u⁻¹ = Q u⁻¹ v⁻¹` (``, `OuvryPolychronakos.tex:125`).
-/
theorem yInv_mul_xInv (Q : Rˣ) :
    QuantumTorus.yInv Q * QuantumTorus.xInv Q =
      (Q : R) • (QuantumTorus.xInv Q * QuantumTorus.yInv Q) := QuantumTorus.y_inv_mul_x_inv Q

/-- Left multiplication of a basis monomial by a step basis element multiplies the coefficient by
`Q^(x * dy)` and translates `(x, y)` by `(dx, dy)`. -/
theorem basis_step_mul_basis (Q : Rˣ) (s : Fin 2 → ℤ) (x y : ℤ) :
    (QuantumTorus.basis (s 0) (s 1) : QuantumTorus Q) * QuantumTorus.basis x y =
      ((Q ^ (x * s 1) : Rˣ) : R) • QuantumTorus.basis (x + s 0) (y + s 1) := by
  rw [QuantumTorus.basis_mul_basis, mul_comm (s 1) x, add_comm (s 0) x, add_comm (s 1) y]

private theorem squareHopping_eq_sum_boolPair (Q : Rˣ) :
    squareHopping Q =
      ∑ b : Bool × Bool,
        (QuantumTorus.basis (stepOfBoolPair b 0) (stepOfBoolPair b 1) : QuantumTorus Q) := by
  rw [squareHopping_def, QuantumTorus.x_def, QuantumTorus.xInv_def, QuantumTorus.y_def,
    QuantumTorus.yInv_def]
  simp [Fintype.sum_prod_type, add_assoc, add_comm, add_left_comm]

private def appendFunEquiv (n : ℕ) :
    (Bool × Bool) × (Fin n → Bool × Bool) ≃ (Fin (n + 1) → Bool × Bool) where
  toFun p i := Fin.lastCases p.1 p.2 i
  invFun f := (f (Fin.last n), fun i ↦ f i.castSucc)
  left_inv := fun ⟨b, f⟩ ↦ Prod.ext (by simp) (by funext i; simp)
  right_inv f := by funext i; refine Fin.lastCases ?_ ?_ i <;> simp

private def appendStepEquiv (n : ℕ) : (Bool × Bool) × SquareWalk n ≃ SquareWalk (n + 1) :=
  ((Equiv.prodCongr (Equiv.refl _) (squareWalkEquivFun n)).trans (appendFunEquiv n)).trans
    (squareWalkEquivFun (n + 1)).symm

private theorem appendStepEquiv_step_castSucc {n : ℕ} (b : Bool × Bool) (γ : SquareWalk n)
    (i : Fin n) :
    (appendStepEquiv n (b, γ)).1.stepVec i.castSucc = γ.1.stepVec i := by
  simp [appendStepEquiv, appendFunEquiv, stepOfBoolPair_boolPairOfStep (γ.1.stepVec_mem i)]

private theorem appendStepEquiv_step_last {n : ℕ} (b : Bool × Bool) (γ : SquareWalk n) :
    (appendStepEquiv n (b, γ)).1.stepVec (Fin.last n) = stepOfBoolPair b := by
  simp [appendStepEquiv, appendFunEquiv]

private theorem appendStepEquiv_last_vertex {n : ℕ} (b : Bool × Bool) (γ : SquareWalk n) :
    (appendStepEquiv n (b, γ)).1.vertex (Fin.last (n + 1)) =
      γ.1.vertex (Fin.last n) + stepOfBoolPair b := by
  rw [squareWalk_last_eq_sum, squareWalk_last_eq_sum, Fin.sum_univ_castSucc]
  simp_rw [appendStepEquiv_step_castSucc, appendStepEquiv_step_last]

private theorem appendStepEquiv_vertex_castSucc {n : ℕ} (b : Bool × Bool) (γ : SquareWalk n)
    (t : Fin (n + 1)) :
    (appendStepEquiv n (b, γ)).1.vertex t.castSucc = γ.1.vertex t := by
  rw [squareWalk_vertex_eq_sum, squareWalk_vertex_eq_sum]
  symm
  refine Finset.sum_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective n h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hlt : j.val < n := lt_of_lt_of_le hj (Nat.le_of_lt_succ t.isLt)
    exact ⟨⟨j.val, hlt⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj, rfl⟩
  · intro j _
    exact (appendStepEquiv_step_castSucc b γ j).symm

private theorem appendStepEquiv_signedArea {n : ℕ} (b : Bool × Bool) (γ : SquareWalk n) :
    walkSignedArea (appendStepEquiv n (b, γ)) =
      walkSignedArea γ + γ.1.vertex (Fin.last n) 0 * stepOfBoolPair b 1 := by
  rw [walkSignedArea_def, walkSignedArea_def, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv := congrFun (appendStepEquiv_vertex_castSucc b γ i.castSucc) 0
    rw [hv, appendStepEquiv_step_castSucc]
  · have hv := congrFun (appendStepEquiv_vertex_castSucc b γ (Fin.last n)) 0
    rw [hv, appendStepEquiv_step_last]

/-- Path expansion of `(squareHopping Q) ^ n` as a sum over all length-`n` square walks from the
origin, weighted by `Q ^ (walkSignedArea γ)` at the endpoint basis monomial. -/
theorem squareHopping_pow_eq_sum (Q : Rˣ) (n : ℕ) :
    squareHopping Q ^ n =
      ∑ γ : SquareWalk n,
        ((Q ^ walkSignedArea γ : Rˣ) : R) •
          QuantumTorus.basis (γ.1.vertex (Fin.last n) 0) (γ.1.vertex (Fin.last n) 1) := by
  induction n with
  | zero =>
    have hcard : Fintype.card (SquareWalk 0) = 1 := by
      rw [Fintype.card_congr (squareWalkEquivFun 0)]; simp
    have hsub : Subsingleton (SquareWalk 0) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    let γ₀ : SquareWalk 0 := squareWalkOfFun Fin.elim0
    rw [pow_zero, Fintype.sum_eq_single γ₀ (fun γ hne ↦ absurd (Subsingleton.elim γ γ₀) hne)]
    have hv0 : γ₀.1.vertex 0 = 0 := γ₀.2
    simp [walkSignedArea_def, hv0]
  | succ n ih =>
    rw [pow_succ', ih, squareHopping_eq_sum_boolPair, Finset.sum_mul]
    simp_rw [Finset.mul_sum, mul_smul_comm, basis_step_mul_basis, smul_smul]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (appendStepEquiv n) _ _ fun ⟨b, γ⟩ ↦ ?_
    have hv := appendStepEquiv_last_vertex b γ
    have ha := appendStepEquiv_signedArea b γ
    rw [hv, ha, zpow_add, Units.val_mul, mul_comm ((Q ^ walkSignedArea γ : Rˣ) : R)]
    rfl

/-- **Quantum torus hopping formula** (``, `OuvryPolychronakos.tex:147`): the constant
term of `(u + u⁻¹ + v + v⁻¹)^n` in `QuantumTorus Q` equals
`∑_{A=-⌊n^2/16⌋}^{⌊n^2/16⌋} C_n(A) Q^A`. -/
theorem squareHopping_pow_constTerm (Q : Rˣ) (n : ℕ) :
    QuantumTorus.constTerm Q (squareHopping Q ^ n) =
      ∑ A ∈ Finset.Icc (-((n ^ 2 / 16 : ℕ) : ℤ)) ((n ^ 2 / 16 : ℕ) : ℤ),
        (squareAreaCount n A : R) * ((Q ^ A : Rˣ) : R) := by
  rw [squareHopping_pow_eq_sum, map_sum]
  simp_rw [map_smul, QuantumTorus.constTerm_basis, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hclosed :
      (∑ γ : SquareWalk n,
        if γ.1.vertex (Fin.last n) 0 = 0 ∧ γ.1.vertex (Fin.last n) 1 = 0 then
          ((Q ^ walkSignedArea γ : Rˣ) : R)
        else 0) =
      ∑ γ : ClosedSquareWalk n, ((Q ^ walkSignedArea γ.toSquareWalk : Rˣ) : R) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun γ _ ↦ γ.toSquareWalk) ?_ ?_ ?_ ?_
    · intro γ _
      simp [γ.2.2]
    · intro γ₁ _ γ₂ _ h
      exact Subtype.ext (congrArg (fun x : SquareWalk n ↦ x.1) h)
    · intro γ hγ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
      have hlast : γ.1.vertex (Fin.last n) = 0 := by
        ext a; fin_cases a <;> simp [hγ.1, hγ.2]
      exact ⟨⟨γ.1, γ.2, hlast⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hclosed]
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun γ (_ : γ ∈ Finset.univ) ↦ walkSignedArea_closed_mem_Icc_div_sixteen γ)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [squareAreaCount_def]
  trans ∑ _γ ∈ Finset.univ.filter (fun γ : ClosedSquareWalk n ↦
      walkSignedArea γ.toSquareWalk = A), ((Q ^ A : Rˣ) : R)
  · exact Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.mp hγ).2]
  · rw [Finset.sum_const, nsmul_eq_mul]

/-- The indeterminate unit `Q = T 1` in `LaurentPolynomial ℤ`. -/
noncomputable def laurentQ : (LaurentPolynomial ℤ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

/-- Definitional value of `laurentQ`. -/
@[simp] theorem laurentQ_val :
    (laurentQ : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 := by rfl

/-- Definitional inverse of `laurentQ`. -/
@[simp] theorem laurentQ_inv_val :
    ((laurentQ⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T (-1) := by
  rfl

/-- Integer powers of `laurentQ` equal `LaurentPolynomial.T A`. -/
@[simp] theorem laurentQ_zpow (A : ℤ) :
    ((laurentQ ^ A : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T A := by
  rcases A with k | k
  · change ((laurentQ ^ (k : ℕ) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T k
    rw [Units.val_pow_eq_pow_val, laurentQ_val, LaurentPolynomial.T_pow, mul_one]
  · change ((laurentQ ^ (-((k + 1 : ℕ) : ℤ)) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ))
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, laurentQ_inv_val,
      LaurentPolynomial.T_pow, mul_neg_one]

private theorem laurent_coeff_sum {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPolynomial ℤ) (A : ℤ) :
    (∑ i ∈ s, f i).coeff A = ∑ i ∈ s, (f i).coeff A := by
  rw [AddMonoidAlgebra.coeff_sum]
  simp

/-- Coefficient extraction over `LaurentPolynomial ℤ`: the `T^A`-coefficient of
`constTerm laurentQ (squareHopping laurentQ ^ n)` is `squareAreaCount n A`. -/
theorem coeff_T_constTerm_squareHopping_pow (n : ℕ) (A : ℤ) :
    (QuantumTorus.constTerm laurentQ (squareHopping laurentQ ^ n)).coeff A =
      (squareAreaCount n A : ℤ) := by
  rw [squareHopping_pow_constTerm, laurent_coeff_sum]
  have hterm : ∀ k : ℤ,
      (((squareAreaCount n k : LaurentPolynomial ℤ) *
        ((laurentQ ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)).coeff A) =
        if k = A then (squareAreaCount n k : ℤ) else 0 := by
    intro k
    rw [laurentQ_zpow, LaurentPolynomial.coeff_natCast_mul, LaurentPolynomial.T_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hA : A ∈ Finset.Icc (-((n ^ 2 / 16 : ℕ) : ℤ)) ((n ^ 2 / 16 : ℕ) : ℤ)
  · rw [Finset.sum_ite_eq' _ A, ite_eq_left_iff.mpr (fun h ↦ absurd hA h)]
  · rw [Finset.sum_ite_eq' _ A, ite_eq_right_iff.mpr (fun h ↦ absurd h hA),
      squareAreaCount_eq_zero_of_not_mem_Icc_div_sixteen hA, Nat.cast_zero]

private theorem squareHopping_sq (Q : Rˣ) :
    squareHopping Q ^ 2 =
      (4 : R) • QuantumTorus.basis 0 0 +
      QuantumTorus.basis 2 0 + QuantumTorus.basis (-2) 0 +
      QuantumTorus.basis 0 2 + QuantumTorus.basis 0 (-2) +
      (1 + (Q : R)) • QuantumTorus.basis 1 1 +
      (1 + ((Q⁻¹ : Rˣ) : R)) • QuantumTorus.basis 1 (-1) +
      (1 + ((Q⁻¹ : Rˣ) : R)) • QuantumTorus.basis (-1) 1 +
      (1 + (Q : R)) • QuantumTorus.basis (-1) (-1) := by
  have hQinv : ((Q ^ (-1 : ℤ) : Rˣ) : R) = ((Q⁻¹ : Rˣ) : R) := by rw [zpow_neg_one]
  rw [sq, squareHopping_def, QuantumTorus.x_def, QuantumTorus.xInv_def, QuantumTorus.y_def,
    QuantumTorus.yInv_def]
  simp only [add_mul, mul_add, QuantumTorus.basis_mul_basis, mul_zero, mul_neg, mul_one,
    zpow_zero, Units.val_one, one_smul, zpow_one, hQinv]
  apply QuantumTorus.ext_coeff
  intro a b
  simp only [map_add, map_smul, QuantumTorus.coeff_basis, smul_eq_mul]
  by_cases ha : a = 0 ∨ a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 <;>
    by_cases hb : b = 0 ∨ b = 1 ∨ b = -1 ∨ b = 2 ∨ b = -2
  · rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      simp <;> ring
  · rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      simp [show (0 : ℤ) ≠ b by omega, show (1 : ℤ) ≠ b by omega,
        show (-1 : ℤ) ≠ b by omega, show (2 : ℤ) ≠ b by omega, show (-2 : ℤ) ≠ b by omega]
  · rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      simp [show (0 : ℤ) ≠ a by omega, show (1 : ℤ) ≠ a by omega,
        show (-1 : ℤ) ≠ a by omega, show (2 : ℤ) ≠ a by omega, show (-2 : ℤ) ≠ a by omega]
  · simp [show (0 : ℤ) ≠ a by omega, show (1 : ℤ) ≠ a by omega,
      show (-1 : ℤ) ≠ a by omega, show (2 : ℤ) ≠ a by omega, show (-2 : ℤ) ≠ a by omega]

/-- Explicit `n = 4` evaluation (`OuvryPolychronakos.tex:150`):
`constTerm Q ((u + u⁻¹ + v + v⁻¹)^4) = 28 + 4 Q + 4 Q⁻¹`. -/
theorem constTerm_squareHopping_pow_four (Q : Rˣ) :
    QuantumTorus.constTerm Q (squareHopping Q ^ 4) =
      28 + 4 * (Q : R) + 4 * ((Q⁻¹ : Rˣ) : R) := by
  have h4 : squareHopping Q ^ 4 = squareHopping Q ^ 2 * squareHopping Q ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
  rw [h4, squareHopping_sq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, QuantumTorus.basis_mul_basis,
    map_add, map_smul, QuantumTorus.constTerm_basis, smul_eq_mul]
  norm_num
  ring

private theorem squareAreaCount_four_eq (A : ℤ) :
    (squareAreaCount 4 A : ℤ) =
      (if A = 0 then 28 else 0) + (if A = 1 then 4 else 0) + (if A = -1 then 4 else 0) := by
  have h := coeff_T_constTerm_squareHopping_pow 4 A
  rw [constTerm_squareHopping_pow_four, laurentQ_val, laurentQ_inv_val] at h
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add] at h
  change ((28 : LaurentPolynomial ℤ)).coeff A +
      ((4 : LaurentPolynomial ℤ) * LaurentPolynomial.T 1).coeff A +
      ((4 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1)).coeff A =
    (squareAreaCount 4 A : ℤ) at h
  rw [show (28 : LaurentPolynomial ℤ) = ((28 : ℕ) : LaurentPolynomial ℤ) * 1 by norm_num,
    show (4 : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 =
      ((4 : ℕ) : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 by norm_num,
    show (4 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) =
      ((4 : ℕ) : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) by norm_num,
    LaurentPolynomial.coeff_natCast_mul, LaurentPolynomial.coeff_natCast_mul,
    LaurentPolynomial.coeff_natCast_mul, LaurentPolynomial.coeff_one,
    LaurentPolynomial.T_apply, LaurentPolynomial.T_apply] at h
  simp only [Nat.cast_ofNat, eq_comm (a := (1 : ℤ)), eq_comm (a := (-1 : ℤ))] at h
  omega

/-- Among the `36` closed 4-step square walks, `C_4(0) = 28` have signed area `0`. -/
theorem squareAreaCount_four_zero : squareAreaCount 4 0 = 28 := by
  have h := squareAreaCount_four_eq 0
  norm_num at h
  exact Nat.cast_injective h

/-- Among the `36` closed 4-step square walks, `C_4(1) = 4` have signed area `1`. -/
theorem squareAreaCount_four_one : squareAreaCount 4 1 = 4 := by
  have h := squareAreaCount_four_eq 1
  norm_num at h
  exact Nat.cast_injective h

/-- Among the `36` closed 4-step square walks, `C_4(-1) = 4` have signed area `-1`. -/
theorem squareAreaCount_four_neg_one : squareAreaCount 4 (-1) = 4 := by
  rw [squareAreaCount_neg, squareAreaCount_four_one]

/-- No closed 4-step square walk has signed area `|A| > 1`. -/
theorem squareAreaCount_four_eq_zero_of_one_lt_abs {A : ℤ} (hA : 1 < |A|) :
    squareAreaCount 4 A = 0 := by
  have h := squareAreaCount_four_eq A
  have h0 : A ≠ 0 := by rcases lt_abs.mp hA with hgt | hlt <;> omega
  have h1 : A ≠ 1 := by rcases lt_abs.mp hA with hgt | hlt <;> omega
  have hm1 : A ≠ -1 := by rcases lt_abs.mp hA with hgt | hlt <;> omega
  have hz : (squareAreaCount 4 A : ℤ) = 0 := by
    simpa [h0, h1, hm1] using h
  exact Nat.cast_eq_zero.mp hz

end QuantumTorusHopping

end Papers.arxiv_2110_09394
