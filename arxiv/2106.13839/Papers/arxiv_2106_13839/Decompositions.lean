module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Miguel Arrazola, Olivia Di Matteo,
   Nicolás Quesada, Soran Jahangiri, Alain Delgado, Nathan Killoran, "Universal quantum circuits
   for quantum chemistry", arXiv:2106.13839, https://arxiv.org/abs/2106.13839, DOI:
   https://doi.org/10.22331/q-2022-06-20-742. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13839.Defs
public import Papers.arxiv_2106_13839.Gates
public import Papers.arxiv_2106_13839.Gradients
public import Papers.arxiv_2106_13839.Universality
public import Papers.arxiv_2106_13839.StatePrep

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CNOT and Pauli-`Y` rotation decompositions of single- and double-excitation gates (Appendix A)

This module formalizes Appendix A (`main.tex:509-537`, Figs. 11–12) of Arrazola et al.,
*Universal quantum circuits for quantum chemistry* (`arXiv:2106.13839`), decomposing real single-
and double-excitation Givens rotations over the standard hardware gate set of single-qubit
Pauli-`Y` rotations `R_y(φ)` and two-qubit `CNOT` gates (`Cslib.Quantum.Gate.cnot`), together
with non-degenerate joint non-vacuity witnesses for the main theorems of the paper.

## Main definitions

* `Papers.arxiv_2106_13839.ryGate`: single-qubit Pauli-`Y` rotation
  `R_y(φ) = [[cos(φ/2), -sin(φ/2)], [sin(φ/2), cos(φ/2)]] = exp(-i (φ/2) Y)`.
* `Papers.arxiv_2106_13839.cnotRyGateSet`: the hardware gate set `{CNOT} ∪ {R_y(φ) | φ ∈ ℝ}`.
* `Papers.arxiv_2106_13839.controlledRyCircuit`: 4-gate CNOT + `R_y` decomposition of a
  controlled `R_y(φ)` gate (middle 4 gates of Fig. 12, `main.tex:523`).
* `Papers.arxiv_2106_13839.singleExcitationCnotRyCircuit`: 6-gate decomposition (4 CNOTs +
  2 `R_y(±θ)`) of `givensGate θ` (Fig. 12, `main.tex:521-524`).
* `Papers.arxiv_2106_13839.doubleExcitationCnotRyCircuit`: 22-gate decomposition (14 CNOTs +
  8 `R_y(±θ/4)`) of `doubleExcitationGate (givensMat2 θ)` (Fig. 11, `main.tex:513-516`, adapted
  from Anselmetti et al. 2021).

## Main results

* `Papers.arxiv_2106_13839.ryGate_eq_exp`: `R_y(φ) = exp(-i (φ/2) Y)`.
* `Papers.arxiv_2106_13839.controlledRyCircuit_matrix`: exactness of the 4-gate controlled-`R_y`
  decomposition.
* `Papers.arxiv_2106_13839.singleExcitationCnotRyCircuit_matrix`,
  `Papers.arxiv_2106_13839.singleExcitationCnotRyCircuit_halfAngle`: exactness of Fig. 12 for
  `G(θ)` (angles `±θ`) and `G(θ/2)` (angles `±θ/2`).
* `Papers.arxiv_2106_13839.doubleExcitationCnotRyCircuit_matrix`,
  `Papers.arxiv_2106_13839.doubleExcitationCnotRyCircuit_halfAngle`: exactness of Fig. 11 for
  `G^(2)(θ)` (angles `±θ/4`) and `G^(2)(θ/2)` (angles `±θ/8`).
* `Papers.arxiv_2106_13839.witness_universality_and_statePrep`,
  `Papers.arxiv_2106_13839.witness_h3Plus_and_gradients`: non-degenerate joint witnesses
  demonstrating non-vacuity of all main theorem hypotheses.

## References

* J. M. Arrazola, O. Di Matteo, N. Quesada, S. Jahangiri, A. Delgado, and N. Killoran,
  *Universal quantum circuits for quantum chemistry*, Quantum **6**, 742 (2022),
  `arXiv:2106.13839`, Appendix A.
* G.-L. R. Anselmetti, D. Wierichs, C. Gogolin, and R. M. Parrish, *Local, expressive,
  quantum-number-preserving VQE ansätze for fermionic systems*, New J. Phys. **23**, 113010
  (2021).
-/

public section

namespace Papers.arxiv_2106_13839

open scoped BigOperators
open Cslib.Quantum Finset Matrix NormedSpace

/-! ### Single-qubit Pauli-`Y` rotation `R_y(φ)` and the `{CNOT, R_y}` gate set -/

/-- The single-qubit **Pauli-`Y` rotation gate**
`R_y(φ) = [[cos(φ/2), -sin(φ/2)], [sin(φ/2), cos(φ/2)]] = exp(-i (φ/2) Y)`. -/
noncomputable def ryGate (φ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x : Fin 1 → Bool ↦ (givensMat2 (φ / 2)).1 (y 0) (x 0), by
    have hU := Matrix.mem_unitaryGroup_iff.mp (givensMat2 (φ / 2)).2
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    let eqv : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun z ↦ z 0
        invFun := fun b _ ↦ b
        left_inv := fun z ↦ funext fun i ↦ by fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    have hsum : ∑ z : Fin 1 → Bool,
        (Matrix.of fun y x : Fin 1 → Bool ↦ (givensMat2 (φ / 2)).1 (y 0) (x 0)) y z *
        star ((Matrix.of fun y x : Fin 1 → Bool ↦ (givensMat2 (φ / 2)).1 (y 0) (x 0)) x z) =
        ∑ b : Bool, (givensMat2 (φ / 2)).1 (y 0) b * star ((givensMat2 (φ / 2)).1 (x 0) b) :=
      Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl)
    simp only [Matrix.star_apply]
    rw [hsum]
    have htot := congrFun (congrFun hU (y 0)) (x 0)
    have hyx : y = x ↔ y 0 = x 0 :=
      ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
    rw [if_congr hyx rfl rfl]
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using htot⟩

/-- Matrix entries of `ryGate φ`. -/
theorem ryGate_apply (φ : ℝ) (y x : Fin 1 → Bool) :
    (ryGate φ : Matrix _ _ ℂ) y x = (givensMat2 (φ / 2) : Matrix Bool Bool ℂ) (y 0) (x 0) := by
  rfl

/-- `ryGate φ` equals the matrix exponential `exp(-i (φ/2) Y)` on `Bool`. -/
theorem ryGate_eq_exp (φ : ℝ) :
    (givensMat2 (φ / 2) : Matrix Bool Bool ℂ) =
      exp ((Complex.I * (-(φ / 2) : ℝ)) • pauliY) := by
  rw [exp_I_smul_of_mul_self_eq_one pauliY_mul_self]
  ext a b
  cases a <;> cases b <;>
    simp only [givensMat2_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      pauliY_apply, smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_one, mul_zero, add_zero, zero_add]
  · linear_combination -(Real.sin (φ / 2) : ℂ) * Complex.I_sq
  · linear_combination (Real.sin (φ / 2) : ℂ) * Complex.I_sq

/-- Pauli-`X` conjugation flips the sign of `givensMat2`:
`X * givensMat2 α * X = givensMat2 (-α)`. -/
private theorem swapMat2_mul_givensMat2_mul_swapMat2 (α : ℝ) :
    swapMat2 * givensMat2 α * swapMat2 = givensMat2 (-α) := by
  apply Subtype.ext
  ext a b
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_bool]
  simp only [Matrix.mul_apply, Fintype.sum_bool]
  cases a <;> cases b <;>
    simp [swapMat2_apply, givensMat2_apply, Real.cos_neg, Real.sin_neg]

/-- The standard hardware gate set of `CNOT` and single-qubit Pauli-`Y` rotations `R_y(φ)`
(Appendix A, `main.tex:515, 523, 530`). -/
def cnotRyGateSet : Set (Σ k, Gate k) :=
  {g | g = ⟨2, Gate.cnot⟩ ∨ ∃ φ : ℝ, g = ⟨1, ryGate φ⟩}

/-! ### Helper wire embeddings and qubit-0 block action -/

private def emb1 {N : ℕ} (w : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ ↦ w, fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩

private def emb2 {N : ℕ} (w₀ w₁ : Fin N) (h : w₀ ≠ w₁) : Fin 2 ↪ Fin N :=
  ⟨![w₀, w₁], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [h, h.symm] at hij ⊢⟩

/-- Matrix entries of `Gate.cnot` (`Cslib.Quantum.Gate.cnot`): flips wire `1` iff wire `0` is
`true`. -/
private theorem cnot_apply (y x : Fin 2 → Bool) :
    (Gate.cnot : Matrix _ _ ℂ) y x =
      if y 0 = x 0 ∧ y 1 = xor (x 0) (x 1) then 1 else 0 := by
  have h : (Gate.cnot : Matrix _ _ ℂ) y x =
      if y = Function.update x 1 (xor (x 1) (x 0)) then 1 else 0 :=
    Gate.ofPerm_apply _ y x
  rw [h]
  have hiff : y = Function.update x 1 (xor (x 1) (x 0)) ↔
      y 0 = x 0 ∧ y 1 = xor (x 0) (x 1) := by
    simp [funext_iff, Fin.forall_fin_two, Bool.xor_comm]
  rw [if_congr hiff rfl rfl]

/-- A gate `G : Gate (m + 1)` acts **fiberwise on wire `0`** with `2 × 2` unitary family
`U : (Fin m → Bool) → unitaryGroup Bool ℂ` if it leaves wires `1..m` unchanged and applies
`U tail` to wire `0`. -/
private def IsWire0Fiber {m : ℕ} (G : Gate (m + 1))
    (U : (Fin m → Bool) → unitaryGroup Bool ℂ) : Prop :=
  ∀ y x : Fin (m + 1) → Bool,
    G.1 y x =
      if (fun i : Fin m ↦ y i.succ) = (fun i : Fin m ↦ x i.succ) then
        (U (fun i : Fin m ↦ x i.succ)).1 (y 0) (x 0)
      else 0

private theorem isWire0Fiber_one {m : ℕ} :
    IsWire0Fiber (1 : Gate (m + 1)) (fun _ ↦ 1) := by
  intro y x
  rw [OneMemClass.coe_one, Matrix.one_apply]
  have hyx : y = x ↔ (fun i : Fin m ↦ y i.succ) = (fun i : Fin m ↦ x i.succ) ∧ y 0 = x 0 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨ht, h0⟩; funext i; exact Fin.cases h0 (fun j ↦ congrFun ht j) i
  rw [if_congr hyx rfl rfl]
  split_ifs <;> simp_all

private theorem isWire0Fiber_mul {m : ℕ} {G₁ G₂ : Gate (m + 1)}
    {U₁ U₂ : (Fin m → Bool) → unitaryGroup Bool ℂ}
    (h₁ : IsWire0Fiber G₁ U₁) (h₂ : IsWire0Fiber G₂ U₂) :
    IsWire0Fiber (G₂ * G₁) (fun t ↦ U₂ t * U₁ t) := by
  intro y x
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  let eqv : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
    { toFun := fun z ↦ (z 0, fun i ↦ z i.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun z ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun p ↦ by ext <;> simp }
  have hsum : ∑ z : Fin (m + 1) → Bool, G₂.1 y z * G₁.1 z x =
      ∑ p : Bool × (Fin m → Bool),
        (if (fun i : Fin m ↦ y i.succ) = p.2 then (U₂ p.2).1 (y 0) p.1 else 0) *
        (if p.2 = (fun i : Fin m ↦ x i.succ) then (U₁ (fun i : Fin m ↦ x i.succ)).1 p.1 (x 0)
          else 0) :=
    Fintype.sum_equiv eqv _ _ (fun z ↦ by rw [h₂ y z, h₁ z x]; rfl)
  rw [hsum, Fintype.sum_prod_type]
  by_cases ht : (fun i : Fin m ↦ y i.succ) = (fun i : Fin m ↦ x i.succ)
  · rw [ite_eq_left ht, Submonoid.coe_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (fun i : Fin m ↦ x i.succ)]
    · simp [ht]
    · intro t _ htx; simp [htx]
    · intro h; exact absurd (mem_univ _) h
  · rw [ite_eq_right ht]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases htx : t = fun i : Fin m ↦ x i.succ
    · rw [htx]; simp [ht]
    · simp [htx]

/-- Placing `ryGate φ` on wire `0` acts fiberwise as `givensMat2 (φ / 2)`. -/
private theorem isWire0Fiber_place_ry {m : ℕ} (φ : ℝ) :
    IsWire0Fiber (place (emb1 (0 : Fin (m + 1))) (ryGate φ)) (fun _ ↦ givensMat2 (φ / 2)) := by
  intro y x
  rw [place_apply, ryGate_apply]
  have hiff : (∀ j : Fin (m + 1), (¬∃ i : Fin 1, emb1 (0 : Fin (m + 1)) i = j) → y j = x j) ↔
      (fun i : Fin m ↦ y i.succ) = (fun i : Fin m ↦ x i.succ) := by
    constructor
    · intro h; funext i
      exact h i.succ fun ⟨k, hk⟩ ↦ Fin.succ_ne_zero i (show i.succ = 0 from hk.symm)
    · intro h j hj
      refine Fin.cases (fun h0 ↦ ?_) (fun i _ ↦ congrFun h i) j hj
      exact absurd ⟨0, rfl⟩ h0
  rw [if_congr hiff rfl rfl]
  rfl

/-- Placing `CNOT` with control `c.succ` and target `0` acts fiberwise as `X^{t c}`. -/
private theorem isWire0Fiber_place_cnot_to_zero {m : ℕ} (c : Fin m) :
    IsWire0Fiber
      (place (emb2 c.succ (0 : Fin (m + 1)) (Fin.succ_ne_zero c)) Gate.cnot)
      (fun t ↦ if t c then swapMat2 else 1) := by
  intro y x
  rw [place_apply, cnot_apply]
  have h0 : emb2 c.succ (0 : Fin (m + 1)) (Fin.succ_ne_zero c) 0 = c.succ := rfl
  have h1 : emb2 c.succ (0 : Fin (m + 1)) (Fin.succ_ne_zero c) 1 = 0 := rfl
  simp only [Function.comp_apply, h0, h1]
  have hiff : ((∀ j : Fin (m + 1),
      (¬∃ i : Fin 2, emb2 c.succ (0 : Fin (m + 1)) (Fin.succ_ne_zero c) i = j) → y j = x j) ∧
      y c.succ = x c.succ) ↔
      (fun i : Fin m ↦ y i.succ) = (fun i : Fin m ↦ x i.succ) := by
    constructor
    · rintro ⟨hoff, hc⟩
      funext i
      by_cases hic : i = c
      · subst hic; exact hc
      · refine hoff i.succ ?_
        rintro ⟨k, hk⟩
        fin_cases k
        · exact hic (Fin.succ_injective _ (by simpa [h0] using hk.symm))
        · exact Fin.succ_ne_zero i (by simpa [h1] using hk.symm)
    · intro h
      refine ⟨fun j hno ↦ ?_, congrFun h c⟩
      refine Fin.cases (fun h0' ↦ ?_) (fun i _ ↦ congrFun h i) j hno
      exact absurd ⟨1, h1⟩ h0'
  by_cases ht : (fun i : Fin m ↦ y i.succ) = (fun i : Fin m ↦ x i.succ)
  · have hpair := hiff.mpr ht
    rw [ite_eq_left hpair.1, ite_eq_left ht]
    simp only [hpair.2, true_and]
    rcases Bool.eq_false_or_eq_true (x c.succ) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (y 0) with hy0 | hy0 <;>
      rcases Bool.eq_false_or_eq_true (x 0) with hx0 | hx0 <;>
      simp [hx, hy0, hx0, swapMat2_apply]
  · rw [ite_eq_right ht]
    split_ifs with hoff hcond
    · exact absurd (hiff.mp ⟨hoff, hcond.1⟩) ht
    · rfl
    · rfl

/-! ### 4-gate Controlled-`R_y` and 6-gate Single-Excitation Decomposition (Fig. 12) -/

/-- The **4-gate CNOT + `R_y` circuit for controlled-`R_y(φ)`** (middle 4 gates of Fig. 12,
`main.tex:523`), with control on wire `1` (`|1⟩`) and target on wire `0`. -/
noncomputable def controlledRyCircuit (φ : ℝ) : Circuit 2 :=
  [ ⟨1, ryGate (φ / 2), emb1 0⟩,
    ⟨2, Gate.cnot, emb2 1 0 (by decide)⟩,
    ⟨1, ryGate (-(φ / 2)), emb1 0⟩,
    ⟨2, Gate.cnot, emb2 1 0 (by decide)⟩ ]

/-- Every gate in `controlledRyCircuit φ` belongs to `cnotRyGateSet`. -/
theorem controlledRyCircuit_isOver (φ : ℝ) :
    (controlledRyCircuit φ).IsOver cnotRyGateSet := by
  intro g hg
  simp only [controlledRyCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact Or.inr ⟨φ / 2, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨-(φ / 2), rfl⟩
  · exact Or.inl rfl

/-- `controlledRyCircuit φ` acts fiberwise on wire `0` as `givensMat2 (φ / 2)` when wire `1` is
`true`, and as `1` when wire `1` is `false`. -/
theorem controlledRyCircuit_matrix (φ : ℝ) (y x : Fin 2 → Bool) :
    (Circuit.matrix (controlledRyCircuit φ) : Matrix _ _ ℂ) y x =
      if y 1 = x 1 then
        if x 1 = true then (givensMat2 (φ / 2) : Matrix Bool Bool ℂ) (y 0) (x 0)
        else if y 0 = x 0 then 1 else 0
      else 0 := by
  have hfib : IsWire0Fiber (Circuit.matrix (controlledRyCircuit φ))
      (fun t : Fin 1 → Bool ↦ if t 0 then givensMat2 (φ / 2) else 1) := by
    have h1 := isWire0Fiber_place_ry (m := 1) (φ / 2)
    have h2 := isWire0Fiber_place_cnot_to_zero (m := 1) (0 : Fin 1)
    have h3 := isWire0Fiber_place_ry (m := 1) (-(φ / 2))
    have h4 := isWire0Fiber_place_cnot_to_zero (m := 1) (0 : Fin 1)
    have hprod := isWire0Fiber_mul (isWire0Fiber_mul (isWire0Fiber_mul h1 h2) h3) h4
    have hmat : Circuit.matrix (controlledRyCircuit φ) =
        place (emb2 (0 : Fin 1).succ (0 : Fin 2) (Fin.succ_ne_zero 0)) Gate.cnot *
        (place (emb1 (0 : Fin 2)) (ryGate (-(φ / 2))) *
          (place (emb2 (0 : Fin 1).succ (0 : Fin 2) (Fin.succ_ne_zero 0)) Gate.cnot *
            place (emb1 (0 : Fin 2)) (ryGate (φ / 2)))) := by
      simp [controlledRyCircuit, Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.matrix,
        mul_assoc]
    rw [hmat]
    intro a b
    rw [hprod a b]
    congr 1
    have hfib_eq :
        (if b (Fin.succ 0) = true then swapMat2 else 1) *
          (givensMat2 (-(φ / 2) / 2) *
            ((if b (Fin.succ 0) = true then swapMat2 else 1) * givensMat2 (φ / 2 / 2))) =
        if b (Fin.succ 0) = true then givensMat2 (φ / 2) else 1 := by
      rcases Bool.eq_false_or_eq_true (b (Fin.succ 0)) with hb | hb
      · simp only [hb, ↓reduceIte]
        rw [← mul_assoc, ← mul_assoc, swapMat2_mul_givensMat2_mul_swapMat2, givensMat2_mul]
        congr 1
        ring
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, one_mul, givensMat2_mul]
        rw [← givensMat2_zero]
        congr 1
        ring
    exact congrArg (fun M : unitaryGroup Bool ℂ ↦ M.1 (a 0) (b 0)) hfib_eq
  have h := hfib y x
  have htail : ((fun i : Fin 1 ↦ y i.succ) = fun i : Fin 1 ↦ x i.succ) ↔ y 1 = x 1 := by
    simp [funext_iff]
  rw [h, if_congr htail rfl rfl]
  by_cases h1 : y 1 = x 1
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : x 1 = true
    · simp [h2]
    · simp [h2, Matrix.one_apply]
  · rw [ite_eq_right h1, ite_eq_right h1]

/-- **6-gate single-excitation decomposition over `{CNOT, R_y}`** (Appendix A, Fig. 12,
`main.tex:521-524`): 4 CNOTs and 2 `R_y(±θ)` gates implementing `givensGate θ`. -/
noncomputable def singleExcitationCnotRyCircuit (θ : ℝ) : Circuit 2 :=
  [ ⟨2, Gate.cnot, emb2 0 1 (by decide)⟩ ] ++
  controlledRyCircuit (2 * θ) ++
  [ ⟨2, Gate.cnot, emb2 0 1 (by decide)⟩ ]

/-- Every gate in `singleExcitationCnotRyCircuit θ` belongs to `cnotRyGateSet`. -/
theorem singleExcitationCnotRyCircuit_isOver (θ : ℝ) :
    (singleExcitationCnotRyCircuit θ).IsOver cnotRyGateSet := by
  refine circuit_isOver_append (circuit_isOver_append ?_ (controlledRyCircuit_isOver (2 * θ))) ?_
  · intro g hg; have := List.mem_singleton.mp hg; subst this; exact Or.inl rfl
  · intro g hg; have := List.mem_singleton.mp hg; subst this; exact Or.inl rfl

/-- **Exactness of the Fig. 12 single-excitation decomposition (`main.tex:521-524`)**:
`Circuit.matrix (singleExcitationCnotRyCircuit θ) = givensGate θ`. -/
theorem singleExcitationCnotRyCircuit_matrix (θ : ℝ) :
    Circuit.matrix (singleExcitationCnotRyCircuit θ) = givensGate θ := by
  have hcnot01 : place (emb2 (0 : Fin 2) 1 (by decide)) Gate.cnot = Gate.cnot := by
    apply Subtype.ext; ext a b
    rw [place_apply]
    have hoff : ∀ j : Fin 2, (¬∃ i : Fin 2, emb2 (0 : Fin 2) 1 (by decide) i = j) → a j = b j :=
      fun j hj ↦ by fin_cases j <;> exact absurd (by first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩) hj
    rw [ite_eq_left hoff]
    have hcomp (z : Fin 2 → Bool) : z ∘ emb2 (0 : Fin 2) 1 (by decide) = z :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hcomp a, hcomp b]
  let σ (z : Fin 2 → Bool) : Fin 2 → Bool := ![z 0, xor (z 0) (z 1)]
  have hσ_inv (z : Fin 2 → Bool) : σ (σ z) = z := by
    funext i; fin_cases i <;> simp [σ]
  have hcnot_entry (a b : Fin 2 → Bool) :
      (Gate.cnot : Matrix _ _ ℂ) a b = if a = σ b then 1 else 0 := by
    rw [cnot_apply]
    have hiff : a = σ b ↔ a 0 = b 0 ∧ a 1 = xor (b 0) (b 1) := by
      simp [σ, funext_iff, Fin.forall_fin_two]
    rw [if_congr hiff rfl rfl]
  have hmat : Circuit.matrix (singleExcitationCnotRyCircuit θ) =
      Gate.cnot * (Circuit.matrix (controlledRyCircuit (2 * θ)) * Gate.cnot) := by
    simp only [singleExcitationCnotRyCircuit, Circuit.matrix_append, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul, PlacedGate.matrix, hcnot01]
  apply Subtype.ext
  ext y x
  rw [hmat, Submonoid.coe_mul, Matrix.mul_apply]
  have hmid (w : Fin 2 → Bool) :
      (Circuit.matrix (controlledRyCircuit (2 * θ)) * Gate.cnot).1 w x =
        (Circuit.matrix (controlledRyCircuit (2 * θ))).1 w (σ x) := by
    rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single (σ x)]
    · rw [hcnot_entry (σ x) x, ite_eq_left rfl, mul_one]
    · intro z _ hz; rw [hcnot_entry z x, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  simp_rw [hmid]
  rw [Finset.sum_eq_single (σ y)]
  · rw [hcnot_entry y (σ y), hσ_inv, ite_eq_left rfl, one_mul, controlledRyCircuit_matrix,
      givensGate_apply, twoLevelUnitary_apply]
    have h2 : 2 * θ / 2 = θ := by ring
    rw [h2]
    have h01 (z : Fin 2 → Bool) : z = ket01 ↔ z 0 = false ∧ z 1 = true := by
      simp [funext_iff, Fin.forall_fin_two, ket01_apply]
    have h10 (z : Fin 2 → Bool) : z = ket10 ↔ z 0 = true ∧ z 1 = false := by
      simp [funext_iff, Fin.forall_fin_two, ket10_apply]
    have hyx : y = x ↔ y 0 = x 0 ∧ y 1 = x 1 := by simp [funext_iff, Fin.forall_fin_two]
    rw [if_congr (h01 y) (if_congr (h01 x) rfl (if_congr (h10 x) rfl rfl))
      (if_congr (h10 y) (if_congr (h01 x) rfl (if_congr (h10 x) rfl rfl)) (if_congr hyx rfl rfl))]
    simp only [σ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases Bool.eq_false_or_eq_true (y 0) with hy0 | hy0 <;>
      rcases Bool.eq_false_or_eq_true (y 1) with hy1 | hy1 <;>
      rcases Bool.eq_false_or_eq_true (x 0) with hx0 | hx0 <;>
      rcases Bool.eq_false_or_eq_true (x 1) with hx1 | hx1 <;>
      simp [hy0, hy1, hx0, hx1, givensMat2_apply]
  · intro w _ hwy
    rw [hcnot_entry y w, ite_eq_right, zero_mul]
    intro h; apply hwy
    have := congrArg σ h; rw [hσ_inv] at this; exact this.symm
  · intro h; exact absurd (mem_univ _) h

/-- **Half-angle corollary for Fig. 12 (`main.tex:523`)**: `givensGate (θ / 2)` decomposes into
4 CNOTs and 2 Pauli-`Y` rotations with angles `±θ/2`. -/
theorem singleExcitationCnotRyCircuit_halfAngle (θ : ℝ) :
    Circuit.matrix (singleExcitationCnotRyCircuit (θ / 2)) = givensGate (θ / 2) :=
  singleExcitationCnotRyCircuit_matrix (θ / 2)

/-! ### 22-gate Double-Excitation Decomposition (Fig. 11, Anselmetti et al. 2021) -/

/-- The 16-gate Gray-code uniformly controlled `R_y(2θ)` circuit on wire `0` controlled on
`(q₁, q₂, q₃) = (0, 1, 1)` using 8 `R_y(±θ/4)` gates and 8 CNOTs (`main.tex:513-516`, Fig. 11). -/
noncomputable def triplyControlledRy011Circuit (θ : ℝ) : Circuit 4 :=
  [ ⟨1, ryGate (θ / 4), emb1 0⟩,
    ⟨2, Gate.cnot, emb2 1 0 (by decide)⟩,
    ⟨1, ryGate (θ / 4), emb1 0⟩,
    ⟨2, Gate.cnot, emb2 2 0 (by decide)⟩,
    ⟨1, ryGate (-(θ / 4)), emb1 0⟩,
    ⟨2, Gate.cnot, emb2 1 0 (by decide)⟩,
    ⟨1, ryGate (-(θ / 4)), emb1 0⟩,
    ⟨2, Gate.cnot, emb2 3 0 (by decide)⟩,
    ⟨1, ryGate (θ / 4), emb1 0⟩,
    ⟨2, Gate.cnot, emb2 1 0 (by decide)⟩,
    ⟨1, ryGate (θ / 4), emb1 0⟩,
    ⟨2, Gate.cnot, emb2 2 0 (by decide)⟩,
    ⟨1, ryGate (-(θ / 4)), emb1 0⟩,
    ⟨2, Gate.cnot, emb2 1 0 (by decide)⟩,
    ⟨1, ryGate (-(θ / 4)), emb1 0⟩,
    ⟨2, Gate.cnot, emb2 3 0 (by decide)⟩ ]

/-- Every gate in `triplyControlledRy011Circuit θ` belongs to `cnotRyGateSet`. -/
theorem triplyControlledRy011Circuit_isOver (θ : ℝ) :
    (triplyControlledRy011Circuit θ).IsOver cnotRyGateSet := by
  intro g hg
  simp only [triplyControlledRy011Circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩

/-- `triplyControlledRy011Circuit θ` applies `givensMat2 θ` (`R_y(2θ)`) on wire `0` iff
`(q₁, q₂, q₃) = (false, true, true)`, and acts as the identity otherwise. -/
private theorem triplyControlledRy011Circuit_fiber (θ : ℝ) :
    IsWire0Fiber (Circuit.matrix (triplyControlledRy011Circuit θ))
      (fun t : Fin 3 → Bool ↦
        if t 0 = false ∧ t 1 = true ∧ t 2 = true then givensMat2 θ else 1) := by
  -- Compose the 16 fiberwise unitaries explicitly.
  let f (α : ℝ) : (Fin 3 → Bool) → unitaryGroup Bool ℂ := fun _ ↦ givensMat2 (α / 2)
  let c (k : Fin 3) : (Fin 3 → Bool) → unitaryGroup Bool ℂ :=
    fun t ↦ if t k then swapMat2 else 1
  have hr (α : ℝ) : IsWire0Fiber (place (emb1 (0 : Fin 4)) (ryGate α)) (f α) :=
    isWire0Fiber_place_ry (m := 3) α
  have hc (k : Fin 3) :
      IsWire0Fiber (place (emb2 k.succ (0 : Fin 4) (Fin.succ_ne_zero k)) Gate.cnot) (c k) :=
    isWire0Fiber_place_cnot_to_zero (m := 3) k
  have hstep1 := isWire0Fiber_mul (hr (θ / 4)) (hc 0)
  have hstep2 := isWire0Fiber_mul (isWire0Fiber_mul hstep1 (hr (θ / 4))) (hc 1)
  have hstep3 := isWire0Fiber_mul (isWire0Fiber_mul hstep2 (hr (-(θ / 4)))) (hc 0)
  have hstep4 := isWire0Fiber_mul (isWire0Fiber_mul hstep3 (hr (-(θ / 4)))) (hc 2)
  have hstep5 := isWire0Fiber_mul (isWire0Fiber_mul hstep4 (hr (θ / 4))) (hc 0)
  have hstep6 := isWire0Fiber_mul (isWire0Fiber_mul hstep5 (hr (θ / 4))) (hc 1)
  have hstep7 := isWire0Fiber_mul (isWire0Fiber_mul hstep6 (hr (-(θ / 4)))) (hc 0)
  have hstep8 := isWire0Fiber_mul (isWire0Fiber_mul hstep7 (hr (-(θ / 4)))) (hc 2)
  have hmat : Circuit.matrix (triplyControlledRy011Circuit θ) =
      place (emb2 (2 : Fin 3).succ (0 : Fin 4) (Fin.succ_ne_zero 2)) Gate.cnot *
      (place (emb1 (0 : Fin 4)) (ryGate (-(θ / 4))) *
      (place (emb2 (0 : Fin 3).succ (0 : Fin 4) (Fin.succ_ne_zero 0)) Gate.cnot *
      (place (emb1 (0 : Fin 4)) (ryGate (-(θ / 4))) *
      (place (emb2 (1 : Fin 3).succ (0 : Fin 4) (Fin.succ_ne_zero 1)) Gate.cnot *
      (place (emb1 (0 : Fin 4)) (ryGate (θ / 4)) *
      (place (emb2 (0 : Fin 3).succ (0 : Fin 4) (Fin.succ_ne_zero 0)) Gate.cnot *
      (place (emb1 (0 : Fin 4)) (ryGate (θ / 4)) *
      (place (emb2 (2 : Fin 3).succ (0 : Fin 4) (Fin.succ_ne_zero 2)) Gate.cnot *
      (place (emb1 (0 : Fin 4)) (ryGate (-(θ / 4))) *
      (place (emb2 (0 : Fin 3).succ (0 : Fin 4) (Fin.succ_ne_zero 0)) Gate.cnot *
      (place (emb1 (0 : Fin 4)) (ryGate (-(θ / 4))) *
      (place (emb2 (1 : Fin 3).succ (0 : Fin 4) (Fin.succ_ne_zero 1)) Gate.cnot *
      (place (emb1 (0 : Fin 4)) (ryGate (θ / 4)) *
      (place (emb2 (0 : Fin 3).succ (0 : Fin 4) (Fin.succ_ne_zero 0)) Gate.cnot *
       place (emb1 (0 : Fin 4)) (ryGate (θ / 4)))))))))))))))) := by
    simp [triplyControlledRy011Circuit, Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.matrix,
      mul_assoc]
  have hconj (α : ℝ) : swapMat2 * givensMat2 α = givensMat2 (-α) * swapMat2 := by
    calc swapMat2 * givensMat2 α
        = swapMat2 * givensMat2 α * (swapMat2 * swapMat2) := by rw [swapMat2_mul_self, mul_one]
      _ = (swapMat2 * givensMat2 α * swapMat2) * swapMat2 := by rw [← mul_assoc]
      _ = givensMat2 (-α) * swapMat2 := by rw [swapMat2_mul_givensMat2_mul_swapMat2]
  have hswap_cancel (M : unitaryGroup Bool ℂ) : M * swapMat2 * swapMat2 = M := by
    rw [mul_assoc, swapMat2_mul_self, mul_one]
  intro y x
  rw [hmat, hstep8 y x]
  congr 1
  let t : Fin 3 → Bool := fun i ↦ x i.succ
  have hfiber_eq :
      c 2 t * (f (-(θ / 4)) t * (c 0 t * (f (-(θ / 4)) t * (c 1 t * (f (θ / 4) t *
      (c 0 t * (f (θ / 4) t * (c 2 t * (f (-(θ / 4)) t * (c 0 t * (f (-(θ / 4)) t *
      (c 1 t * (f (θ / 4) t * (c 0 t * f (θ / 4) t)))))))))))))) =
      if t 0 = false ∧ t 1 = true ∧ t 2 = true then givensMat2 θ else 1 := by
    simp only [c, f]
    rcases Bool.eq_false_or_eq_true (t 0) with ht0 | ht0 <;>
      rcases Bool.eq_false_or_eq_true (t 1) with ht1 | ht1 <;>
      rcases Bool.eq_false_or_eq_true (t 2) with ht2 | ht2 <;>
      simp only [ht0, ht1, ht2, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul,
        true_and, false_and, and_false, hconj, ← mul_assoc, hswap_cancel,
        givensMat2_mul]
    all_goals
      first
      | (rw [← givensMat2_zero]; congr 1; ring)
      | (congr 1; ring)
  exact congrArg (fun M : unitaryGroup Bool ℂ ↦ M.1 (y 0) (x 0)) hfiber_eq

/-- The 3-CNOT basis-change layer `CNOT(0→1), CNOT(0→2), CNOT(0→3)` mapping `|0011⟩ ↦ |0011⟩`
and `|1100⟩ ↦ |1011⟩`. -/
private noncomputable def doubleExcitationOuterCnots : Circuit 4 :=
  [ ⟨2, Gate.cnot, emb2 0 1 (by decide)⟩,
    ⟨2, Gate.cnot, emb2 0 2 (by decide)⟩,
    ⟨2, Gate.cnot, emb2 0 3 (by decide)⟩ ]

/-- **22-gate double-excitation decomposition over `{CNOT, R_y}`** (Appendix A, Fig. 11,
`main.tex:513-516`, adapted from Anselmetti et al. 2021): 14 CNOTs and 8 Pauli-`Y` rotations
`R_y(±θ/4)` implementing `doubleExcitationGate (givensMat2 θ)`. -/
noncomputable def doubleExcitationCnotRyCircuit (θ : ℝ) : Circuit 4 :=
  doubleExcitationOuterCnots ++ triplyControlledRy011Circuit θ ++ doubleExcitationOuterCnots

/-- Every gate in `doubleExcitationCnotRyCircuit θ` belongs to `cnotRyGateSet`. -/
theorem doubleExcitationCnotRyCircuit_isOver (θ : ℝ) :
    (doubleExcitationCnotRyCircuit θ).IsOver cnotRyGateSet := by
  have hout : doubleExcitationOuterCnots.IsOver cnotRyGateSet := by
    intro g hg
    simp only [doubleExcitationOuterCnots, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact Or.inl rfl
  exact circuit_isOver_append (circuit_isOver_append hout (triplyControlledRy011Circuit_isOver θ))
    hout

/-- Action of a single `CNOT(0 → k)` on 4 qubits. -/
private theorem place_cnot_from_zero_entry (k : Fin 3) (y x : Fin 4 → Bool) :
    (place (emb2 (0 : Fin 4) k.succ (Fin.succ_ne_zero k).symm) Gate.cnot : Matrix _ _ ℂ) y x =
      if y = Function.update x k.succ (xor (x 0) (x k.succ)) then 1 else 0 := by
  rw [place_apply, cnot_apply]
  have h0 : emb2 (0 : Fin 4) k.succ (Fin.succ_ne_zero k).symm 0 = 0 := rfl
  have h1 : emb2 (0 : Fin 4) k.succ (Fin.succ_ne_zero k).symm 1 = k.succ := rfl
  simp only [Function.comp_apply, h0, h1]
  let σx : Fin 4 → Bool := Function.update x k.succ (xor (x 0) (x k.succ))
  have hiff : ((∀ j : Fin 4,
      (¬∃ i : Fin 2, emb2 (0 : Fin 4) k.succ (Fin.succ_ne_zero k).symm i = j) → y j = x j) ∧
      y 0 = x 0 ∧ y k.succ = xor (x 0) (x k.succ)) ↔ y = σx := by
    constructor
    · rintro ⟨hoff, hy0, hyk⟩
      funext j
      by_cases hj0 : j = 0
      · subst hj0; simp [σx, hy0, (Fin.succ_ne_zero k).symm]
      · by_cases hjk : j = k.succ
        · subst hjk; simp [σx, hyk]
        · have hno : ¬∃ i : Fin 2, emb2 (0 : Fin 4) k.succ (Fin.succ_ne_zero k).symm i = j := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hj0 (by simpa [h0] using hi.symm)
            · exact hjk (by simpa [h1] using hi.symm)
          simp [σx, hjk, hoff j hno]
    · rintro rfl
      refine ⟨fun j hno ↦ ?_, ?_, ?_⟩
      · have hjk : j ≠ k.succ := fun h ↦ hno ⟨1, by rw [h1, h]⟩
        simp [σx, hjk]
      · simp [σx, (Fin.succ_ne_zero k).symm]
      · simp [σx]
  by_cases hoff : ∀ j : Fin 4,
      (¬∃ i : Fin 2, emb2 (0 : Fin 4) k.succ (Fin.succ_ne_zero k).symm i = j) → y j = x j
  · rw [ite_eq_left hoff]
    have hiff' : (y 0 = x 0 ∧ y k.succ = xor (x 0) (x k.succ)) ↔ y = σx :=
      ⟨fun h ↦ hiff.mp ⟨hoff, h⟩, fun h ↦ (hiff.mpr h).2⟩
    rw [if_congr hiff' rfl rfl]
  · rw [ite_eq_right hoff]
    exact (ite_eq_right fun h ↦ hoff (hiff.mpr h).1).symm

/-- **Exactness of the Fig. 11 double-excitation decomposition (`main.tex:513-516`)**:
`Circuit.matrix (doubleExcitationCnotRyCircuit θ) = doubleExcitationGate (givensMat2 θ)`. -/
theorem doubleExcitationCnotRyCircuit_matrix (θ : ℝ) :
    Circuit.matrix (doubleExcitationCnotRyCircuit θ) = doubleExcitationGate (givensMat2 θ) := by
  let σ (z : Fin 4 → Bool) : Fin 4 → Bool :=
    ![z 0, xor (z 0) (z 1), xor (z 0) (z 2), xor (z 0) (z 3)]
  have hσ_inv (z : Fin 4 → Bool) : σ (σ z) = z := by
    funext i; fin_cases i <;> simp [σ]
  have hout_entry (y x : Fin 4 → Bool) :
      (Circuit.matrix doubleExcitationOuterCnots : Matrix _ _ ℂ) y x =
        if y = σ x then 1 else 0 := by
    have hmat : Circuit.matrix doubleExcitationOuterCnots =
        place (emb2 (0 : Fin 4) (2 : Fin 3).succ (Fin.succ_ne_zero 2).symm) Gate.cnot *
        (place (emb2 (0 : Fin 4) (1 : Fin 3).succ (Fin.succ_ne_zero 1).symm) Gate.cnot *
         place (emb2 (0 : Fin 4) (0 : Fin 3).succ (Fin.succ_ne_zero 0).symm) Gate.cnot) := by
      simp [doubleExcitationOuterCnots, Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.matrix,
        mul_assoc]
    rw [hmat, Submonoid.coe_mul, Matrix.mul_apply]
    let x1 := Function.update x (0 : Fin 3).succ (xor (x 0) (x (0 : Fin 3).succ))
    let x2 := Function.update x1 (1 : Fin 3).succ (xor (x1 0) (x1 (1 : Fin 3).succ))
    let x3 := Function.update x2 (2 : Fin 3).succ (xor (x2 0) (x2 (2 : Fin 3).succ))
    have hmid (w : Fin 4 → Bool) :
        (place (emb2 (0 : Fin 4) (1 : Fin 3).succ (Fin.succ_ne_zero 1).symm) Gate.cnot *
          place (emb2 (0 : Fin 4) (0 : Fin 3).succ (Fin.succ_ne_zero 0).symm) Gate.cnot).1 w x =
          if w = x2 then 1 else 0 := by
      rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x1]
      · rw [place_cnot_from_zero_entry 0 x1 x, ite_eq_left rfl, mul_one,
          place_cnot_from_zero_entry 1 w x1]
      · intro z _ hz; rw [place_cnot_from_zero_entry 0 z x, ite_eq_right hz, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hmid]
    rw [Finset.sum_eq_single x2]
    · rw [ite_eq_left rfl, mul_one, place_cnot_from_zero_entry 2 y x2]
      have hx3 : x3 = σ x := by
        funext i; fin_cases i <;> simp [x3, x2, x1, σ]
      change (if y = x3 then (1 : ℂ) else 0) = if y = σ x then 1 else 0
      rw [hx3]
    · intro w _ hw; rw [ite_eq_right hw, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  let Out : Gate 4 := Circuit.matrix doubleExcitationOuterCnots
  let Mid : Gate 4 := Circuit.matrix (triplyControlledRy011Circuit θ)
  have hmat : Circuit.matrix (doubleExcitationCnotRyCircuit θ) = Out * (Mid * Out) := by
    simp only [doubleExcitationCnotRyCircuit, Circuit.matrix_append, Out, Mid]
  apply Subtype.ext
  ext y x
  rw [hmat, Submonoid.coe_mul, Matrix.mul_apply]
  have hmid (w : Fin 4 → Bool) : (Mid * Out).1 w x = Mid.1 w (σ x) := by
    rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single (σ x)]
    · rw [hout_entry (σ x) x, ite_eq_left rfl, mul_one]
    · intro z _ hz; rw [hout_entry z x, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  simp_rw [hmid]
  rw [Finset.sum_eq_single (σ y)]
  · rw [hout_entry y (σ y), hσ_inv, ite_eq_left rfl, one_mul,
      triplyControlledRy011Circuit_fiber θ (σ y) (σ x), doubleExcitationGate_apply,
      twoLevelUnitary_apply]
    have h01 (z : Fin 4 → Bool) : z = ket0l1l 2 ↔
        z 0 = false ∧ z 1 = false ∧ z 2 = true ∧ z 3 = true := by
      simp [funext_iff, Fin.forall_fin_succ, ket0l1l_apply]
    have h10 (z : Fin 4 → Bool) : z = ket1l0l 2 ↔
        z 0 = true ∧ z 1 = true ∧ z 2 = false ∧ z 3 = false := by
      simp [funext_iff, Fin.forall_fin_succ, ket1l0l_apply]
    have hyx : y = x ↔ y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 ∧ y 3 = x 3 := by
      simp [funext_iff, Fin.forall_fin_succ]
    have htail : ((fun i : Fin 3 ↦ σ y i.succ) = fun i : Fin 3 ↦ σ x i.succ) ↔
        xor (y 0) (y 1) = xor (x 0) (x 1) ∧
        xor (y 0) (y 2) = xor (x 0) (x 2) ∧
        xor (y 0) (y 3) = xor (x 0) (x 3) := by
      simp [σ, funext_iff, Fin.forall_fin_succ]
    rw [if_congr htail rfl rfl,
      if_congr (h01 y) (if_congr (h01 x) rfl (if_congr (h10 x) rfl rfl))
        (if_congr (h10 y) (if_congr (h01 x) rfl (if_congr (h10 x) rfl rfl))
          (if_congr hyx rfl rfl))]
    simp only [σ, Matrix.cons_val_zero]
    by_cases hcond : xor (y 0) (y 1) = xor (x 0) (x 1) ∧
        xor (y 0) (y 2) = xor (x 0) (x 2) ∧ xor (y 0) (y 3) = xor (x 0) (x 3)
    · rw [ite_eq_left hcond]
      rcases hcond with ⟨h1, h2, h3⟩
      have hy1 : y 1 = xor (y 0) (xor (x 0) (x 1)) := by
        have := congrArg (xor (y 0)) h1
        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at this
        exact this
      have hy2 : y 2 = xor (y 0) (xor (x 0) (x 2)) := by
        have := congrArg (xor (y 0)) h2
        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at this
        exact this
      have hy3 : y 3 = xor (y 0) (xor (x 0) (x 3)) := by
        have := congrArg (xor (y 0)) h3
        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at this
        exact this
      rw [hy1, hy2, hy3]
      rcases Bool.eq_false_or_eq_true (y 0) with hy0 | hy0 <;>
        rcases Bool.eq_false_or_eq_true (x 0) with hx0 | hx0 <;>
        rcases Bool.eq_false_or_eq_true (x 1) with hx1 | hx1 <;>
        rcases Bool.eq_false_or_eq_true (x 2) with hx2 | hx2 <;>
        rcases Bool.eq_false_or_eq_true (x 3) with hx3 | hx3 <;>
        simp [hy0, hx0, hx1, hx2, hx3, givensMat2_apply]
    · rw [ite_eq_right hcond]
      split_ifs with ha hb hc hd he hf hg
      · exact absurd (by simp [ha, hb]) hcond
      · exact absurd (by simp [ha, hc]) hcond
      · rfl
      · exact absurd (by simp [hd, he]) hcond
      · exact absurd (by simp [hd, hf]) hcond
      · rfl
      · exact absurd (by simp [hg]) hcond
      · rfl
  · intro w _ hwy
    rw [hout_entry y w, ite_eq_right, zero_mul]
    intro h; apply hwy
    have := congrArg σ h; rw [hσ_inv] at this; exact this.symm
  · intro h; exact absurd (mem_univ _) h

/-- **Half-angle corollary for Fig. 11 (`main.tex:515`)**: `doubleExcitationGate (givensMat2 (θ/2))`
decomposes into 14 CNOTs and 8 Pauli-`Y` rotations with angles `±θ/8`. -/
theorem doubleExcitationCnotRyCircuit_halfAngle (θ : ℝ) :
    Circuit.matrix (doubleExcitationCnotRyCircuit (θ / 2)) =
      doubleExcitationGate (givensMat2 (θ / 2)) :=
  doubleExcitationCnotRyCircuit_matrix (θ / 2)

/-! ### Non-degenerate joint non-vacuity witnesses for main theorems -/

/-- **Non-degenerate witness for universality and state preparation**: instantiates
`controlledSingleExcitation_universal_fixedParticle` (`n = 3, k = 1`, nontrivial Givens sector
unitary), `controlledSingleExcitation_universal_particleConserving` (`n = 3`, `fredkinGate true`),
and `statePrep_controlledSingleExcitation` (`n = 3, k = 2`, nontrivial superposition
`(1/√2)(|011⟩ + |101⟩)`). -/
theorem witness_universality_and_statePrep :
    (∃ C : Circuit 5, C.IsOver controlledSingleExcitationGateSet ∧
      ImplementsWithAncilla (dualRailZero 1) C
        (liftSector (restrictSector (fredkinGate true)
          (isParticleConserving_fredkinGate true) 1))) ∧
    (∃ C : Circuit 13, C.IsOver controlledSingleExcitationGateSet ∧
      ImplementsWithAncilla (dualRailZero 5) C (fredkinGate true)) ∧
    (∃ (ψ : Qubits 3) (C : Circuit 5),
      ψ ∈ particleSubspace 3 2 ∧ ‖ψ‖ = 1 ∧ ψ ≠ ket ![false, true, true] ∧
      C.IsOver controlledSingleExcitationGateSet ∧
      Circuit.eval C (embedWithAncilla (dualRailZero 1) (ket ![false, true, true])) =
        embedWithAncilla (dualRailZero 1) ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · exact controlledSingleExcitation_universal_fixedParticle (n := 3) (k := 1)
      (by omega) (by omega)
      (restrictSector (fredkinGate true) (isParticleConserving_fredkinGate true) 1)
  · exact controlledSingleExcitation_universal_particleConserving (fredkinGate true)
      (isParticleConserving_fredkinGate true)
  · let x₁ : Fin 3 → Bool := ![false, true, true]
    let x₂ : Fin 3 → Bool := ![true, false, true]
    let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let ψ : Qubits 3 := s • ket x₁ + s • ket x₂
    have hx₁_w : hammingWeight x₁ = 2 := by
      rw [hammingWeight_eq_card, Finset.card_filter, Fin.sum_univ_three]; decide
    have hx₂_w : hammingWeight x₂ = 2 := by
      rw [hammingWeight_eq_card, Finset.card_filter, Fin.sum_univ_three]; decide
    have hψ_mem : ψ ∈ particleSubspace 3 2 :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (ket_mem_particleSubspace hx₁_w))
        (Submodule.smul_mem _ _ (ket_mem_particleSubspace hx₂_w))
    have hx12 : x₁ ≠ x₂ := by decide
    have hψ_norm : ‖ψ‖ = 1 := by
      have hsq : ‖ψ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hs2 : ‖s‖ ^ 2 = (1 / 2 : ℝ) := by
          simp only [s, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
            inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
        have hsum : ∑ z : Fin 3 → Bool, ‖ψ.ofLp z‖ ^ 2 = ‖ψ.ofLp x₁‖ ^ 2 + ‖ψ.ofLp x₂‖ ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ ({x₁, x₂} : Finset (Fin 3 → Bool)))]
          · rw [Finset.sum_pair hx12]
          · intro z _ hz
            have hz1 : z ≠ x₁ := fun h ↦ hz (by simp [h])
            have hz2 : z ≠ x₂ := fun h ↦ hz (by simp [h])
            simp [ψ, ket_apply, hz1, hz2]
        rw [hsum]
        have h1 : ψ.ofLp x₁ = s := by simp [ψ, ket_apply, hx12]
        have h2 : ψ.ofLp x₂ = s := by simp [ψ, ket_apply, hx12.symm]
        rw [h1, h2, hs2]; ring
      nlinarith [norm_nonneg ψ, sq_nonneg (‖ψ‖ - 1)]
    have hψ_ne : ψ ≠ ket x₁ := by
      intro h
      have h2 := congrArg (fun φ : Qubits 3 ↦ φ.ofLp x₂) h
      simp only [ψ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, hx12.symm,
        ↓reduceIte, mul_zero, mul_one, zero_add] at h2
      have hs0 : s ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr
        (by norm_num))))
      exact hs0 h2
    obtain ⟨C, hCov, hCeval⟩ := statePrep_controlledSingleExcitation (n := 3) (k := 2)
      (by omega) (by omega) ψ hψ_mem hψ_norm
    have hhead : (lexWeightKList 3 2)[0]'(by rw [length_lexWeightKList]; decide) = x₁ := by
      simp [lexWeightKList_three_two, x₁]
    rw [hhead] at hCeval
    exact ⟨ψ, C, hψ_mem, hψ_norm, hψ_ne, hCov, hCeval⟩

/-- **Non-degenerate witness for `H₃⁺` state preparation and Givens parameter-shift gradients**:
instantiates `h3PlusCircuit_prepares`, `h3Plus_uncontrolled_last_gate_amplitude`, and
`parameterShift_givensGate` at concrete non-trivial parameters. -/
theorem witness_h3Plus_and_gradients :
    (Circuit.eval (h3PlusCircuit (1 / 2) (1 / 2) (1 / 2) (1 / 2)) (ket h3Ket110000) =
      (1 / 2 : ℂ) • ket h3Ket110000 + (1 / 2 : ℂ) • ket h3Ket001100 +
      (1 / 2 : ℂ) • ket h3Ket000011 + (1 / 2 : ℂ) • ket h3Ket100100) ∧
    ((Circuit.eval (h3PlusCircuitUncontrolled (1 / 2) (1 / 2) (1 / 2) (1 / 2))
      (ket h3Ket110000)).ofLp h3Ket011000 ≠ 0) ∧
    (let K : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
        Matrix.diagonal fun z ↦ if z 0 then 1 else -1
     let C₂ : ℝ → ℝ → ℂ := fun t₁ t₂ ↦
       expectationCost (fun _ ↦ ((givensPlus (t₁ / 2) * givensMinus (t₂ / 2) : Gate 2) :
         Matrix _ _ ℂ)) K (ket ket01) 0
     deriv (expectationCost (fun t ↦ (givensGate t : Matrix _ _ ℂ)) K (ket ket01)) (Real.pi / 4) =
       ((C₂ (Real.pi / 4 + Real.pi / 2) (Real.pi / 4) -
         C₂ (Real.pi / 4 - Real.pi / 2) (Real.pi / 4)) +
        (C₂ (Real.pi / 4) (Real.pi / 4 + Real.pi / 2) -
         C₂ (Real.pi / 4) (Real.pi / 4 - Real.pi / 2))) /
       (2 * (Real.sin (Real.pi / 2) : ℂ))) := by
  have hnorm : ‖(1 / 2 : ℂ)‖ ^ 2 + ‖(1 / 2 : ℂ)‖ ^ 2 + ‖(1 / 2 : ℂ)‖ ^ 2 + ‖(1 / 2 : ℂ)‖ ^ 2 =
      1 := by
    norm_num
  refine ⟨h3PlusCircuit_prepares _ _ _ _ hnorm,
    h3Plus_uncontrolled_last_gate_amplitude _ _ _ _ hnorm (by norm_num) (by norm_num), ?_⟩
  exact parameterShift_givensGate _ (ket ket01) (Real.pi / 4) (Real.pi / 2)
    (by rw [Real.sin_pi_div_two]; norm_num)

end Papers.arxiv_2106_13839
