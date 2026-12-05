module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naixu Guo, Kosuke Mitarai, Keisuke Fujii,
   "Nonlinear transformation of complex amplitudes via quantum singular value transformation",
   arXiv:2107.10764, https://arxiv.org/abs/2107.10764. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10764.MultiControlled
public import Papers.arxiv_2107_10764.QSP
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definite-Parity Quantum Singular Value Transformation

This module establishes the definite-parity Quantum Singular Value Transformation (GSLW19
Theorem 17) on top of the Quantum Signal Processing phase-extraction theorem in `QSP.lean` and the
linear-size multi-controlled phase circuits in `MultiControlled.lean`.

## Main definitions

* `Papers.«arxiv-2107.10764».projPhaseGate`, `ctrlProjPhaseGate`: projector-controlled phase
  rotations `e^{i φ (2 Π_a - I)}` and their multi-controlled versions for LCU circuits.
* `Papers.«arxiv-2107.10764».ctrlProjPhaseOracleCircuit`: elementary `O(c + a)`-gate,
  `0`-oracle implementation of `ctrlProjPhaseGate` with `c + a + 1` clean work ancillas.
* `Papers.«arxiv-2107.10764».qsvtDefParityGate`: the alternating definite-parity QSVT unitary
  `R_{Φ_0} U^{±} R_{Φ_1} ⋯ U R_{Φ_d}`.

## Main results

* `Papers.«arxiv-2107.10764».blockExtract_qsvtDefParityGate_eq_of_blockExtract_eq`: the extracted
  block of `qsvtDefParityGate` depends solely on the extracted block `blockExtract a n U`.
* `Papers.«arxiv-2107.10764».blockExtract_qsvtDefParityGate_of_hermitian`: exact eigenvalue
  transformation `P(A)` for exact block-encodings of Hermitian contractions `A`.
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset Polynomial
open scoped Matrix.Norms.L2Operator

/-! ### Ancilla Subspace Decomposition and Projector-Controlled Phase Gates -/

/-- A state `v : Qubits (a + n)` is supported on the `|0^a⟩`-ancilla subspace. -/
def InAncZero (a n : ℕ) (v : Qubits (a + n)) : Prop :=
  ∀ z : Fin (a + n) → Bool, (splitBitsEquiv a n z).1 ≠ zeroBits a → v.ofLp z = 0

/-- A state `w : Qubits (a + n)` is supported on the orthogonal complement of `|0^a⟩`. -/
def InAncNonZero (a n : ℕ) (w : Qubits (a + n)) : Prop :=
  ∀ z : Fin (a + n) → Bool, (splitBitsEquiv a n z).1 = zeroBits a → w.ofLp z = 0

/-- Orthogonal projection of `ψ : Qubits (a + n)` onto the `|0^a⟩`-ancilla subspace. -/
noncomputable def ancZeroPart (a n : ℕ) (ψ : Qubits (a + n)) : Qubits (a + n) :=
  zeroAncState a n (WithLp.toLp 2 fun y ↦ ψ.ofLp (zeroAncEmbed a n y))

/-- Orthogonal projection of `ψ : Qubits (a + n)` onto the complement of the `|0^a⟩` subspace. -/
noncomputable def ancNonZeroPart (a n : ℕ) (ψ : Qubits (a + n)) : Qubits (a + n) :=
  ψ - ancZeroPart a n ψ

/-- Coordinate formula for `ancZeroPart`. -/
theorem ancZeroPart_apply (a n : ℕ) (ψ : Qubits (a + n)) (z : Fin (a + n) → Bool) :
    (ancZeroPart a n ψ).ofLp z =
      if (splitBitsEquiv a n z).1 = zeroBits a then ψ.ofLp z else 0 := by
  unfold ancZeroPart
  rw [zeroAncState_apply]
  split_ifs with hz
  · have hzeq : zeroAncEmbed a n (splitBitsEquiv a n z).2 = z := by
      apply (splitBitsEquiv a n).injective
      rw [splitBitsEquiv_zeroAncEmbed]
      exact Prod.ext hz.symm rfl
    simp [hzeq]
  · rfl

/-- Coordinate formula for `ancNonZeroPart`. -/
theorem ancNonZeroPart_apply (a n : ℕ) (ψ : Qubits (a + n)) (z : Fin (a + n) → Bool) :
    (ancNonZeroPart a n ψ).ofLp z =
      if (splitBitsEquiv a n z).1 = zeroBits a then 0 else ψ.ofLp z := by
  unfold ancNonZeroPart
  rw [PiLp.sub_apply, ancZeroPart_apply]
  split_ifs <;> simp

private theorem inAncZero_zeroAncState (a n : ℕ) (x : Qubits n) :
    InAncZero a n (zeroAncState a n x) := by
  intro z hz
  simp [zeroAncState_apply, hz]

private theorem inAncNonZero_zero (a n : ℕ) : InAncNonZero a n 0 := fun _ _ ↦ rfl

private theorem inAncNonZero_smul {a n : ℕ} {w : Qubits (a + n)} (c : ℂ)
    (hw : InAncNonZero a n w) : InAncNonZero a n (c • w) := by
  intro z hz
  simp [hw z hz]

private theorem inAncZero_ancZeroPart (a n : ℕ) (ψ : Qubits (a + n)) :
    InAncZero a n (ancZeroPart a n ψ) :=
  inAncZero_zeroAncState a n _

private theorem inAncNonZero_ancNonZeroPart (a n : ℕ) (ψ : Qubits (a + n)) :
    InAncNonZero a n (ancNonZeroPart a n ψ) := by
  intro z hz
  simp [ancNonZeroPart_apply, hz]

/-- Decomposition `ψ = ancZeroPart a n ψ + ancNonZeroPart a n ψ`. -/
theorem ancZeroPart_add_ancNonZeroPart (a n : ℕ) (ψ : Qubits (a + n)) :
    ancZeroPart a n ψ + ancNonZeroPart a n ψ = ψ :=
  add_sub_cancel _ _

/-- Pythagorean identity for the ancilla-zero / ancilla-nonzero decomposition. -/
theorem norm_sq_ancZeroPart_add_ancNonZeroPart (a n : ℕ) (ψ : Qubits (a + n)) :
    ‖ancZeroPart a n ψ‖ ^ 2 + ‖ancNonZeroPart a n ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : (splitBitsEquiv a n z).1 = zeroBits a
  · simp [ancZeroPart_apply, ancNonZeroPart_apply, hz]
  · simp [ancZeroPart_apply, ancNonZeroPart_apply, hz]

private theorem ancZeroPart_unitaryEquiv_zeroAncState (a n : ℕ) (U : Gate (a + n)) (x : Qubits n) :
    ancZeroPart a n (unitaryEquiv U (zeroAncState a n x)) =
      zeroAncState a n
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (blockExtract a n (U : Matrix _ _ ℂ)) x) := by
  unfold ancZeroPart
  congr 1
  ext y
  change ((U : Matrix _ _ ℂ) *ᵥ (zeroAncState a n x).ofLp) (zeroAncEmbed a n y) =
    (blockExtract a n (U : Matrix _ _ ℂ) *ᵥ x.ofLp) y
  exact (blockExtract_mulVec a n (U : Matrix _ _ ℂ) x y).symm

/-- Projector-controlled phase gate `e^{i φ (2 Π_a - I)}` on `a + n` qubits: multiplies the
`|0^a⟩`-ancilla subspace by `e^{i φ}` and its orthogonal complement by `e^{-i φ}`. -/
noncomputable def projPhaseGate (a n : ℕ) (φ : ℝ) : Gate (a + n) :=
  let d : (Fin (a + n) → Bool) → ℂ := fun z ↦
    if (splitBitsEquiv a n z).1 = zeroBits a then
      Complex.exp (Complex.I * (φ : ℂ))
    else
      Complex.exp (-(Complex.I * (φ : ℂ)))
  ⟨Matrix.diagonal d, by
    change Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin (a + n) → Bool) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, d]
        split_ifs
        · rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          simp [Complex.conj_I, Complex.conj_ofReal]
        · rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          simp [Complex.conj_I, Complex.conj_ofReal]
      · simp [hyx, Ne.symm hyx]
    · intro k _ hky
      simp [Ne.symm hky]
    · simp⟩

/-- Entry formula for `projPhaseGate`. -/
theorem projPhaseGate_apply (a n : ℕ) (φ : ℝ) (y x : Fin (a + n) → Bool) :
    (projPhaseGate a n φ : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) y x =
      if y = x then
        if (splitBitsEquiv a n y).1 = zeroBits a then
          Complex.exp (Complex.I * (φ : ℂ))
        else
          Complex.exp (-(Complex.I * (φ : ℂ)))
      else 0 := by
  simp [projPhaseGate, Matrix.diagonal_apply]

/-- `projPhaseGate a n 0` is the identity gate. -/
@[simp] theorem projPhaseGate_zero (a n : ℕ) : projPhaseGate a n 0 = 1 := by
  apply Subtype.ext
  ext y x
  simp [projPhaseGate_apply, Matrix.one_apply]

/-- Action of `projPhaseGate` on a vector supported in the `|0^a⟩`-ancilla subspace. -/
theorem eval_projPhaseGate_inAncZero {a n : ℕ} (φ : ℝ) {v : Qubits (a + n)}
    (hv : InAncZero a n v) :
    unitaryEquiv (projPhaseGate a n φ) v = Complex.exp (Complex.I * (φ : ℂ)) • v := by
  ext z
  simp only [unitaryEquiv_apply, mulVec, dotProduct, projPhaseGate_apply, PiLp.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single z]
  · by_cases hz : (splitBitsEquiv a n z).1 = zeroBits a
    · simp [hz]
    · simp [hz, hv z hz]
  · intro x _ hxz
    simp [Ne.symm hxz]
  · simp

/-- Action of `projPhaseGate` on a vector supported in the complement of `|0^a⟩`. -/
theorem eval_projPhaseGate_inAncNonZero {a n : ℕ} (φ : ℝ) {w : Qubits (a + n)}
    (hw : InAncNonZero a n w) :
    unitaryEquiv (projPhaseGate a n φ) w = Complex.exp (-(Complex.I * (φ : ℂ))) • w := by
  ext z
  simp only [unitaryEquiv_apply, mulVec, dotProduct, projPhaseGate_apply, PiLp.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single z]
  · by_cases hz : (splitBitsEquiv a n z).1 = zeroBits a
    · simp [hz, hw z hz]
    · simp [hz]
  · intro x _ hxz
    simp [Ne.symm hxz]
  · simp

/-- Multi-controlled projector phase gate on `c + (a + n)` qubits: when the first `c` control
qubits match `pat`, applies `projPhaseGate a n φ` on the remaining `a + n` qubits; otherwise
acts as the identity. -/
noncomputable def ctrlProjPhaseGate (c a n : ℕ) (pat : Fin c → Bool) (φ : ℝ) :
    Gate (c + (a + n)) :=
  let cList : List (Fin (c + (a + n)) × Bool) :=
    List.ofFn fun i : Fin c ↦ (Fin.castAdd (a + n) i, pat i)
  let aList : List (Fin (c + (a + n)) × Bool) :=
    List.ofFn fun j : Fin a ↦ (Fin.natAdd c (Fin.castAdd n j), false)
  multiCtrlPhaseGate (c + (a + n)) (cList ++ aList) (2 * φ) *
    multiCtrlPhaseGate (c + (a + n)) cList (-φ)

/-- Basis-state action of `ctrlProjPhaseGate`. -/
theorem eval_ctrlProjPhaseGate_ket (c a n : ℕ) (pat : Fin c → Bool) (φ : ℝ)
    (x : Fin (c + (a + n)) → Bool) :
    unitaryEquiv (ctrlProjPhaseGate c a n pat φ) (ket x) =
      (if (splitBitsEquiv c (a + n) x).1 = pat then
        if (splitBitsEquiv a n (splitBitsEquiv c (a + n) x).2).1 = zeroBits a then
          Complex.exp (Complex.I * (φ : ℂ))
        else
          Complex.exp (-(Complex.I * (φ : ℂ)))
      else 1) • ket x := by
  unfold ctrlProjPhaseGate
  rw [unitaryEquiv_mul, eval_multiCtrlPhaseGate_ket, map_smul, eval_multiCtrlPhaseGate_ket,
    smul_smul]
  have hc : (List.ofFn fun i : Fin c ↦ (Fin.castAdd (a + n) i, pat i)).all
      (fun p ↦ x p.1 == p.2) = decide ((splitBitsEquiv c (a + n) x).1 = pat) := by
    by_cases h : (splitBitsEquiv c (a + n) x).1 = pat
    · simp only [h, decide_true, List.all_eq_true, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff]
      intro i
      have hi := congrFun h i
      simp only [splitBitsEquiv_fst] at hi
      simp [hi]
    · simp only [h, decide_false]
      by_contra hne
      have htrue : (List.ofFn fun i : Fin c ↦ (Fin.castAdd (a + n) i, pat i)).all
          (fun p ↦ x p.1 == p.2) = true := by
        cases h' : (List.ofFn fun i : Fin c ↦ (Fin.castAdd (a + n) i, pat i)).all
            (fun p ↦ x p.1 == p.2) <;> simp_all
      rw [List.all_eq_true] at htrue
      apply h
      ext i
      have hi := htrue (Fin.castAdd (a + n) i, pat i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simpa using hi
  have ha : (List.ofFn fun j : Fin a ↦ (Fin.natAdd c (Fin.castAdd n j), false)).all
      (fun p ↦ x p.1 == p.2) =
      decide ((splitBitsEquiv a n (splitBitsEquiv c (a + n) x).2).1 = zeroBits a) := by
    by_cases h : (splitBitsEquiv a n (splitBitsEquiv c (a + n) x).2).1 = zeroBits a
    · simp only [h, decide_true, List.all_eq_true, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff]
      intro j
      have hj := congrFun h j
      simp only [splitBitsEquiv_fst, splitBitsEquiv_snd, zeroBits_apply] at hj
      simp [hj]
    · simp only [h, decide_false]
      by_contra hne
      have htrue : (List.ofFn fun j : Fin a ↦ (Fin.natAdd c (Fin.castAdd n j), false)).all
          (fun p ↦ x p.1 == p.2) = true := by
        cases h' : (List.ofFn fun j : Fin a ↦ (Fin.natAdd c (Fin.castAdd n j), false)).all
            (fun p ↦ x p.1 == p.2) <;> simp_all
      rw [List.all_eq_true] at htrue
      apply h
      ext j
      have hj := htrue (Fin.natAdd c (Fin.castAdd n j), false) (List.mem_ofFn.mpr ⟨j, rfl⟩)
      simpa using hj
  rw [List.all_append, hc, ha]
  congr 1
  by_cases h1 : (splitBitsEquiv c (a + n) x).1 = pat <;>
    by_cases h2 : (splitBitsEquiv a n (splitBitsEquiv c (a + n) x).2).1 = zeroBits a
  · simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Elementary `OracleCircuit` implementing `ctrlProjPhaseGate c a n pat φ` using
`c + a + 1` clean work ancillas, at most `68 * c + 34 * a + 6` elementary 1- and 2-qubit gates,
and `0` oracle calls. -/
noncomputable def ctrlProjPhaseOracleCircuit {k : ℕ} (c a n : ℕ) (pat : Fin c → Bool) (φ : ℝ) :
    OracleCircuit k ((c + (a + n)) + (c + a + 1)) :=
  let m := c + (a + n)
  let cList : List (Fin m × Bool) := List.ofFn fun i : Fin c ↦ (Fin.castAdd (a + n) i, pat i)
  let aList : List (Fin m × Bool) :=
    List.ofFn fun j : Fin a ↦ (Fin.natAdd c (Fin.castAdd n j), false)
  let e1 : Fin (m + (cList.length + 1)) ↪ Fin (m + (c + a + 1)) :=
    Fin.castLEEmb (by simp only [cList, List.length_ofFn]; omega)
  let e2 : Fin (m + ((cList ++ aList).length + 1)) ↪ Fin (m + (c + a + 1)) :=
    Fin.castLEEmb (by simp only [cList, aList, List.length_append, List.length_ofFn]; omega)
  OracleCircuit.mapWires e1 (multiCtrlPhaseOracleCircuit (k := k) cList (-φ)) ++
    OracleCircuit.mapWires e2 (multiCtrlPhaseOracleCircuit (k := k) (cList ++ aList) (2 * φ))

/-- Elementary gate count bound for `ctrlProjPhaseOracleCircuit`. -/
theorem elemCount_ctrlProjPhaseOracleCircuit {k : ℕ} (c a n : ℕ) (pat : Fin c → Bool) (φ : ℝ) :
    OracleCircuit.elemCount (ctrlProjPhaseOracleCircuit (k := k) c a n pat φ) ≤
      68 * c + 34 * a + 6 := by
  unfold ctrlProjPhaseOracleCircuit
  simp only [OracleCircuit.elemCount_append, OracleCircuit.elemCount_mapWires]
  have h1 := elemCount_multiCtrlPhaseOracleCircuit (k := k)
    (List.ofFn fun i : Fin c ↦ (Fin.castAdd (a + n) i, pat i)) (-φ)
  have h2 := elemCount_multiCtrlPhaseOracleCircuit (k := k)
    ((List.ofFn fun i : Fin c ↦ (Fin.castAdd (a + n) i, pat i)) ++
      (List.ofFn fun j : Fin a ↦ (Fin.natAdd c (Fin.castAdd n j), false))) (2 * φ)
  simp only [List.length_ofFn, List.length_append] at h1 h2
  omega

/-- `ctrlProjPhaseOracleCircuit` uses zero direct oracle calls. -/
@[simp] theorem oracleCount_ctrlProjPhaseOracleCircuit {k : ℕ} (c a n : ℕ) (pat : Fin c → Bool)
    (φ : ℝ) :
    OracleCircuit.oracleCount (ctrlProjPhaseOracleCircuit (k := k) c a n pat φ) = 0 := by
  unfold ctrlProjPhaseOracleCircuit
  simp only [OracleCircuit.oracleCount_append, OracleCircuit.oracleCount_mapWires,
    oracleCount_multiCtrlPhaseOracleCircuit]

/-- `ctrlProjPhaseOracleCircuit` uses zero controlled oracle calls. -/
@[simp] theorem ctrlOracleCount_ctrlProjPhaseOracleCircuit {k : ℕ} (c a n : ℕ) (pat : Fin c → Bool)
    (φ : ℝ) :
    OracleCircuit.ctrlOracleCount (ctrlProjPhaseOracleCircuit (k := k) c a n pat φ) = 0 := by
  unfold ctrlProjPhaseOracleCircuit
  simp only [OracleCircuit.ctrlOracleCount_append, OracleCircuit.ctrlOracleCount_mapWires,
    ctrlOracleCount_multiCtrlPhaseOracleCircuit]

/-- Correctness of `ctrlProjPhaseOracleCircuit`: cleanly implements `ctrlProjPhaseGate c a n pat φ`
with `c + a + 1` clean work ancillas. -/
theorem implements_ctrlProjPhaseOracleCircuit {k : ℕ} (U : Gate k) (c a n : ℕ) (pat : Fin c → Bool)
    (φ : ℝ) :
    ImplementsWithAncillas
      (OracleCircuit.toCircuit U (ctrlProjPhaseOracleCircuit (k := k) c a n pat φ))
      (ctrlProjPhaseGate c a n pat φ) := by
  unfold ctrlProjPhaseOracleCircuit ctrlProjPhaseGate
  simp only [OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_mapWires]
  have h1 := (implements_multiCtrlPhaseOracleCircuit U
    (List.ofFn fun i : Fin c ↦ (Fin.castAdd (a + n) i, pat i)) (-φ)).padAncillas
    (s' := c + a + 1) (by simp only [List.length_ofFn]; omega)
  have h2 := (implements_multiCtrlPhaseOracleCircuit U
    ((List.ofFn fun i : Fin c ↦ (Fin.castAdd (a + n) i, pat i)) ++
      (List.ofFn fun j : Fin a ↦ (Fin.natAdd c (Fin.castAdd n j), false))) (2 * φ)).padAncillas
    (s' := c + a + 1) (by simp only [List.length_append, List.length_ofFn]; omega)
  exact h1.append h2

/-! ### Definite-Parity QSVT Operator and 2D Invariant Subspaces -/

/-- Alternating definite-parity QSVT unitary on `a + n` qubits associated to a block-encoding
unitary `U : Gate (a + n)` and phase vector `Φ : Fin (d + 1) → ℝ`:
* `d = 0`: `R_{Φ_0}`;
* `d + 1`: `R_{Φ_0} · U_{d} · qsvtDefParityGate U (Φ ∘ succ)`, where `U_d = U` if `d` is even and
  `U_d = U†` if `d` is odd. -/
noncomputable def qsvtDefParityGate (a n : ℕ) (U : Gate (a + n)) :
    ∀ {d : ℕ}, (Fin (d + 1) → ℝ) → Gate (a + n)
  | 0, Φ => projPhaseGate a n (Φ 0)
  | d + 1, Φ =>
      projPhaseGate a n (Φ 0) * (if d % 2 = 0 then U else star U) *
        qsvtDefParityGate a n U (fun i ↦ Φ i.succ)

/-- Left-recursive factorization of `qspEval`:
`qspEval Φ x = qspPhase (Φ 0) * qspSignal x * qspEval (Φ ∘ succ) x`. -/
theorem qspEval_succ_left {d : ℕ} (Φ : Fin (d + 2) → ℝ) (x : ℝ) :
    qspEval Φ x = qspPhase (Φ 0) * qspSignal x * qspEval (fun i : Fin (d + 1) ↦ Φ i.succ) x := by
  induction d with
  | zero =>
    rw [qspEval_succ, qspEval_zero, qspEval_zero]
    rfl
  | succ m ih =>
    rw [qspEval_succ, ih (fun i ↦ Φ i.castSucc), qspEval_succ (fun i ↦ Φ i.succ)]
    have heq : (fun i : Fin (m + 1) ↦ Φ i.succ.castSucc) =
        (fun i : Fin (m + 1) ↦ Φ i.castSucc.succ) := by
      ext i; rfl
    rw [heq]
    simp only [Matrix.mul_assoc]
    rfl

/-- Action of `qsvtDefParityGate` on any 2D QSP invariant pair `(vR, wR) ↔ (vL, wL)` with
parameter `σ ∈ [-1, 1]`. -/
theorem qsvtDefParityGate_subspace {a n : ℕ} (U : Gate (a + n)) (σ : ℝ)
    (vR wR vL wL : Qubits (a + n))
    (hvR : InAncZero a n vR) (hwR : InAncNonZero a n wR)
    (hvL : InAncZero a n vL) (hwL : InAncNonZero a n wL)
    (hUvR : unitaryEquiv U vR = (σ : ℂ) • vL + (Real.sqrt (1 - σ ^ 2) : ℂ) • wL)
    (hUwR : unitaryEquiv U wR = (Real.sqrt (1 - σ ^ 2) : ℂ) • vL - (σ : ℂ) • wL)
    (hUsvL : unitaryEquiv (star U) vL = (σ : ℂ) • vR + (Real.sqrt (1 - σ ^ 2) : ℂ) • wR)
    (hUswL : unitaryEquiv (star U) wL = (Real.sqrt (1 - σ ^ 2) : ℂ) • vR - (σ : ℂ) • wR)
    {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    unitaryEquiv (qsvtDefParityGate a n U Φ) vR =
      qspEval Φ σ 0 0 • (if d % 2 = 0 then vR else vL) +
      qspEval Φ σ 1 0 • (if d % 2 = 0 then wR else wL) := by
  induction d with
  | zero =>
    simp only [qsvtDefParityGate, Nat.zero_mod, ↓reduceIte, qspEval_zero]
    rw [eval_projPhaseGate_inAncZero (Φ 0) hvR, (qspPhase_apply (Φ 0)).1,
      (qspPhase_apply (Φ 0)).2.2.1, zero_smul, add_zero]
  | succ m ih =>
    have hstep : qsvtDefParityGate a n U Φ =
        projPhaseGate a n (Φ 0) * (if m % 2 = 0 then U else star U) *
          qsvtDefParityGate a n U (fun i ↦ Φ i.succ) := rfl
    rw [hstep, mul_assoc, unitaryEquiv_mul, unitaryEquiv_mul, ih (fun i ↦ Φ i.succ)]
    set M := qspEval (fun i : Fin (m + 1) ↦ Φ i.succ) σ
    obtain ⟨hp00, hp01, hp10, hp11⟩ := qspPhase_apply (Φ 0)
    obtain ⟨hs00, hs01, hs10, hs11⟩ := qspSignal_apply σ
    have h00 : qspEval Φ σ 0 0 =
        Complex.exp (Complex.I * (Φ 0 : ℂ)) *
          ((σ : ℂ) * M 0 0 + (Real.sqrt (1 - σ ^ 2) : ℂ) * M 1 0) := by
      rw [qspEval_succ_left]
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, hp00, hp01, hs00, hs01]
      ring
    have h10 : qspEval Φ σ 1 0 =
        Complex.exp (-(Complex.I * (Φ 0 : ℂ))) *
          ((Real.sqrt (1 - σ ^ 2) : ℂ) * M 0 0 - (σ : ℂ) * M 1 0) := by
      rw [qspEval_succ_left]
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, hp10, hp11, hs10, hs11]
      ring
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, hm1, ↓reduceIte, map_add, map_sub, map_smul, hUvR, hUwR,
        eval_projPhaseGate_inAncZero _ hvL, eval_projPhaseGate_inAncNonZero _ hwL]
      rw [h00, h10]
      ext z
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, ↓reduceIte, map_add, map_sub, map_smul, hUsvL, hUswL,
        eval_projPhaseGate_inAncZero _ hvR, eval_projPhaseGate_inAncNonZero _ hwR]
      rw [h00, h10]
      ext z
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

/-! ### SVD Action and Block-Encoding Independence of Definite-Parity QSVT -/

/-- Dot product with conjugate-transpose vector equals complex inner product on `EuclideanSpace`. -/
theorem dotProduct_star_eq_inner {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℂ ι) :
    dotProduct (star x.ofLp) y.ofLp = inner ℂ x y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, RCLike.star_def, dotProduct, Pi.star_apply,
    mul_comm]

/-- Squared Euclidean norm of `B v` equals `Re ⟨v, Bᴴ B v⟩`. -/
theorem norm_sq_toEuclideanCLM_eq {n : ℕ}
    (B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (v : Qubits n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ^ 2 =
      (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (Bᴴ * B) v)).re := by
  have h1 : inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) =
      inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (Bᴴ * B) v) := by
    simp only [← dotProduct_star_eq_inner, Matrix.ofLp_toEuclideanCLM]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
  have h2 : (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) B v)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) B v)).re =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [← h2, h1]

private theorem zeroAncState_smul (a n : ℕ) (c : ℂ) (x : Qubits n) :
    zeroAncState a n (c • x) = c • zeroAncState a n x := by
  simpa only [zeroAncIsometry_apply] using (zeroAncIsometry a n).map_smul c x

private theorem zeroAncState_zero (a n : ℕ) : zeroAncState a n 0 = 0 := by
  simpa only [zeroAncIsometry_apply] using (zeroAncIsometry a n).map_zero

private theorem blockExtract_qsvtDefParityGate_on_singular_vec {a n : ℕ} (U : Gate (a + n))
    (v : Qubits n) (hv_norm : ‖v‖ = 1) (ev : ℝ)
    (hev : ((blockExtract a n (U : Matrix _ _ ℂ))ᴴ * (blockExtract a n (U : Matrix _ _ ℂ))) *ᵥ
      v.ofLp = (ev : ℂ) • v.ofLp)
    {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    let B := blockExtract a n (U : Matrix _ _ ℂ)
    let σ := Real.sqrt ev
    let u : Qubits n :=
      if σ = 0 then 0 else ((σ⁻¹ : ℝ) : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) B v
    blockExtract a n (qsvtDefParityGate a n U Φ : Matrix _ _ ℂ) *ᵥ v.ofLp =
      (qspEval Φ σ 0 0 • (if d % 2 = 0 then v else u)).ofLp := by
  intro B σ u
  have hBv_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ^ 2 = ev := by
    rw [norm_sq_toEuclideanCLM_eq]
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (Bᴴ * B) v = (ev : ℂ) • v := by
      ext z
      simp only [Matrix.ofLp_toEuclideanCLM, PiLp.smul_apply, smul_eq_mul]
      exact congrFun hev z
    rw [hmul, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
    simp
  have hev_nn : 0 ≤ ev := by rw [← hBv_sq]; positivity
  have hev_le : ev ≤ 1 := by
    rw [← hBv_sq]
    have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ≤ 1 := by
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * 1 := by
            rw [hv_norm]
            exact mul_le_mul_of_nonneg_right (l2OpNorm_blockExtract_gate_le_one a n U) zero_le_one
        _ = 1 := one_mul 1
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) B v)]
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg ev
  have hσ_sq : σ ^ 2 = ev := Real.sq_sqrt hev_nn
  have hσ_le : σ ≤ 1 := by nlinarith
  have hBv_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) B v = (σ : ℂ) • u := by
    by_cases hσ0 : σ = 0
    · have hBv0 : Matrix.toEuclideanCLM (𝕜 := ℂ) B v = 0 := by
        have hsq0 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ^ 2 = 0 := by
          rw [hBv_sq, ← hσ_sq, hσ0]; norm_num
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      simp [u, hσ0, hBv0]
    · simp only [u, hσ0, ↓reduceIte, smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hσ0, Complex.ofReal_one, one_smul]
  have hBsu_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) Bᴴ u = (σ : ℂ) • v := by
    by_cases hσ0 : σ = 0
    · simp [u, hσ0]
    · simp only [u, hσ0, ↓reduceIte, map_smul]
      have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) Bᴴ (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) =
          (ev : ℂ) • v := by
        ext z
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, PiLp.smul_apply, smul_eq_mul]
        exact congrFun hev z
      rw [hmul, smul_smul, ← Complex.ofReal_mul, ← hσ_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hσ0, one_mul]
  have hu_norm : σ ≠ 0 → ‖u‖ = 1 := by
    intro hσ0
    simp only [u, hσ0, ↓reduceIte, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hσ_nn)]
    have hnormBv : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ = σ := by
      rw [← Real.sqrt_sq (norm_nonneg _), hBv_sq]
    rw [hnormBv, inv_mul_cancel₀ hσ0]
  set vR : Qubits (a + n) := zeroAncState a n v
  set vL : Qubits (a + n) := zeroAncState a n u
  set remL : Qubits (a + n) := ancNonZeroPart a n (unitaryEquiv U vR)
  set remR : Qubits (a + n) := ancNonZeroPart a n (unitaryEquiv (star U) vL)
  set s : ℝ := Real.sqrt (1 - σ ^ 2)
  have hs_sq : s ^ 2 = 1 - σ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hremL_norm_sq : ‖remL‖ ^ 2 = 1 - σ ^ 2 := by
    have hpyth : ‖ancZeroPart a n (unitaryEquiv U vR)‖ ^ 2 + ‖remL‖ ^ 2 =
        ‖unitaryEquiv U vR‖ ^ 2 := norm_sq_ancZeroPart_add_ancNonZeroPart a n (unitaryEquiv U vR)
    have hnormU : ‖unitaryEquiv U vR‖ = 1 := by
      rw [(unitaryEquiv U).norm_map, norm_zeroAncState, hv_norm]
    have hzeroL : ancZeroPart a n (unitaryEquiv U vR) = (σ : ℂ) • vL := by
      rw [ancZeroPart_unitaryEquiv_zeroAncState, hBv_eq, zeroAncState_smul]
    have hnorm_zL : ‖ancZeroPart a n (unitaryEquiv U vR)‖ ^ 2 = σ ^ 2 := by
      rw [hzeroL, norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ_nn]
      by_cases hσ0 : σ = 0
      · simp [hσ0]
      · rw [norm_zeroAncState, hu_norm hσ0, mul_one]
    rw [hnormU, one_pow] at hpyth
    linarith
  have hremR_norm_sq : σ ≠ 0 → ‖remR‖ ^ 2 = 1 - σ ^ 2 := by
    intro hσ0
    have hpyth : ‖ancZeroPart a n (unitaryEquiv (star U) vL)‖ ^ 2 + ‖remR‖ ^ 2 =
        ‖unitaryEquiv (star U) vL‖ ^ 2 :=
      norm_sq_ancZeroPart_add_ancNonZeroPart a n (unitaryEquiv (star U) vL)
    have hnormUs : ‖unitaryEquiv (star U) vL‖ = 1 := by
      rw [(unitaryEquiv (star U)).norm_map, norm_zeroAncState, hu_norm hσ0]
    have hzeroR : ancZeroPart a n (unitaryEquiv (star U) vL) = (σ : ℂ) • vR := by
      rw [ancZeroPart_unitaryEquiv_zeroAncState]
      have hBs : blockExtract a n ((star U : Gate (a + n)) : Matrix _ _ ℂ) = Bᴴ := by
        simp [B, Unitary.coe_star, Matrix.star_eq_conjTranspose]
      rw [hBs, hBsu_eq, zeroAncState_smul]
    have hnorm_zR : ‖ancZeroPart a n (unitaryEquiv (star U) vL)‖ ^ 2 = σ ^ 2 := by
      rw [hzeroR, norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ_nn, norm_zeroAncState,
        hv_norm, mul_one]
    rw [hnormUs, one_pow] at hpyth
    linarith
  set wL : Qubits (a + n) := if s = 0 then 0 else ((s⁻¹ : ℝ) : ℂ) • remL
  set wR : Qubits (a + n) := if s = 0 then 0 else ((s⁻¹ : ℝ) : ℂ) • remR
  have hUvR : unitaryEquiv U vR = (σ : ℂ) • vL + (s : ℂ) • wL := by
    have hzeroL : ancZeroPart a n (unitaryEquiv U vR) = (σ : ℂ) • vL := by
      rw [ancZeroPart_unitaryEquiv_zeroAncState, hBv_eq, zeroAncState_smul]
    rw [← ancZeroPart_add_ancNonZeroPart a n (unitaryEquiv U vR), hzeroL]
    change (σ : ℂ) • vL + remL = (σ : ℂ) • vL + (s : ℂ) • wL
    congr 1
    by_cases hs0 : s = 0
    · have hrem0 : remL = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hremL_norm_sq, ← hs_sq, hs0]; norm_num))
      simp [wL, hs0, hrem0]
    · simp only [wL, hs0, ↓reduceIte, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0,
        Complex.ofReal_one, one_smul]
  have hUsvL : unitaryEquiv (star U) vL = (σ : ℂ) • vR + (s : ℂ) • wR := by
    by_cases hσ0 : σ = 0
    · have hu0 : u = 0 := by simp [u, hσ0]
      have hvL0 : vL = 0 := by simp [vL, hu0, zeroAncState_zero]
      have hremR0 : remR = 0 := by
        ext z
        simp [remR, ancNonZeroPart, ancZeroPart, hvL0, zeroAncState_apply]
      simp [hvL0, hσ0, wR, hremR0]
    · have hzeroR : ancZeroPart a n (unitaryEquiv (star U) vL) = (σ : ℂ) • vR := by
        rw [ancZeroPart_unitaryEquiv_zeroAncState]
        have hBs : blockExtract a n ((star U : Gate (a + n)) : Matrix _ _ ℂ) = Bᴴ := by
          simp [B, Unitary.coe_star, Matrix.star_eq_conjTranspose]
        rw [hBs, hBsu_eq, zeroAncState_smul]
      rw [← ancZeroPart_add_ancNonZeroPart a n (unitaryEquiv (star U) vL), hzeroR]
      change (σ : ℂ) • vR + remR = (σ : ℂ) • vR + (s : ℂ) • wR
      congr 1
      by_cases hs0 : s = 0
      · have hrem0 : remR = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hremR_norm_sq hσ0, ← hs_sq, hs0]; norm_num))
        simp [wR, hs0, hrem0]
      · simp only [wR, hs0, ↓reduceIte, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0,
          Complex.ofReal_one, one_smul]
  have hUswL : unitaryEquiv (star U) wL = (s : ℂ) • vR - (σ : ℂ) • wR := by
    by_cases hs0 : s = 0
    · simp [wL, wR, hs0]
    · have h1 := congrArg (unitaryEquiv (star U)) hUvR
      rw [← unitaryEquiv_mul, Unitary.star_mul_self, unitaryEquiv_one, map_add, map_smul, map_smul,
        hUsvL] at h1
      have h2 : (s : ℂ) • unitaryEquiv (star U) wL = (s : ℂ) • ((s : ℂ) • vR - (σ : ℂ) • wR) := by
        ext z
        have hz := congrFun (congrArg WithLp.ofLp h1) z
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hz ⊢
        have hs_c : (s : ℂ) ^ 2 = 1 - (σ : ℂ) ^ 2 := by exact_mod_cast hs_sq
        linear_combination hz.symm - vR.ofLp z * hs_c
      exact smul_right_injective (Qubits (a + n)) (Complex.ofReal_ne_zero.mpr hs0) h2
  have hUwR : unitaryEquiv U wR = (s : ℂ) • vL - (σ : ℂ) • wL := by
    by_cases hs0 : s = 0
    · simp [wL, wR, hs0]
    · have h1 := congrArg (unitaryEquiv U) hUsvL
      rw [← unitaryEquiv_mul, Unitary.mul_star_self, unitaryEquiv_one, map_add, map_smul, map_smul,
        hUvR] at h1
      have h2 : (s : ℂ) • unitaryEquiv U wR = (s : ℂ) • ((s : ℂ) • vL - (σ : ℂ) • wL) := by
        ext z
        have hz := congrFun (congrArg WithLp.ofLp h1) z
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hz ⊢
        have hs_c : (s : ℂ) ^ 2 = 1 - (σ : ℂ) ^ 2 := by exact_mod_cast hs_sq
        linear_combination hz.symm - vL.ofLp z * hs_c
      exact smul_right_injective (Qubits (a + n)) (Complex.ofReal_ne_zero.mpr hs0) h2
  have hwL : InAncNonZero a n wL := by
    by_cases hs0 : s = 0
    · simp [wL, hs0, inAncNonZero_zero]
    · simp only [wL, hs0, ↓reduceIte]
      exact inAncNonZero_smul _ (inAncNonZero_ancNonZeroPart a n _)
  have hwR : InAncNonZero a n wR := by
    by_cases hs0 : s = 0
    · simp [wR, hs0, inAncNonZero_zero]
    · simp only [wR, hs0, ↓reduceIte]
      exact inAncNonZero_smul _ (inAncNonZero_ancNonZeroPart a n _)
  have hqsvt := qsvtDefParityGate_subspace U σ vR wR vL wL
    (inAncZero_zeroAncState a n v) hwR (inAncZero_zeroAncState a n u) hwL
    hUvR hUwR hUsvL hUswL Φ
  ext y
  rw [blockExtract_mulVec]
  have hy := congrFun (congrArg WithLp.ofLp hqsvt) (zeroAncEmbed a n y)
  have hzeroW : (if d % 2 = 0 then wR else wL).ofLp (zeroAncEmbed a n y) = 0 := by
    split_ifs
    · exact hwR _ (by simp)
    · exact hwL _ (by simp)
  simp only [unitaryEquiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hzeroW, mul_zero,
    add_zero] at hy
  rw [hy]
  split_ifs <;> simp [vR, vL]

/-- The extracted block of `qsvtDefParityGate a n U Φ` depends only on the extracted block
`blockExtract a n U` (and not on the number of ancillas `a` or the rest of the unitary `U`). -/
theorem blockExtract_qsvtDefParityGate_eq_of_blockExtract_eq {a a' n : ℕ}
    (U : Gate (a + n)) (U' : Gate (a' + n))
    (hB : blockExtract a n (U : Matrix _ _ ℂ) = blockExtract a' n (U' : Matrix _ _ ℂ))
    {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    blockExtract a n (qsvtDefParityGate a n U Φ : Matrix _ _ ℂ) =
      blockExtract a' n (qsvtDefParityGate a' n U' Φ : Matrix _ _ ℂ) := by
  set B := blockExtract a n (U : Matrix _ _ ℂ)
  have hH : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have hact : ∀ j : Fin n → Bool,
      blockExtract a n (qsvtDefParityGate a n U Φ : Matrix _ _ ℂ) *ᵥ
        (hH.eigenvectorBasis j).ofLp =
      blockExtract a' n (qsvtDefParityGate a' n U' Φ : Matrix _ _ ℂ) *ᵥ
        (hH.eigenvectorBasis j).ofLp := by
    intro j
    have hv_norm : ‖hH.eigenvectorBasis j‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
    have hev : (Bᴴ * B) *ᵥ (hH.eigenvectorBasis j).ofLp =
        ((hH.eigenvalues j : ℝ) : ℂ) • (hH.eigenvectorBasis j).ofLp := by
      simpa using hH.mulVec_eigenvectorBasis j
    have h1 := blockExtract_qsvtDefParityGate_on_singular_vec U (hH.eigenvectorBasis j)
      hv_norm (hH.eigenvalues j) hev Φ
    have h2 := blockExtract_qsvtDefParityGate_on_singular_vec U' (hH.eigenvectorBasis j)
      hv_norm (hH.eigenvalues j) (by rwa [← hB]) Φ
    rw [h1, h2]
    simp only [B, hB]
  have hlin : Matrix.toEuclideanLin
      (blockExtract a n (qsvtDefParityGate a n U Φ : Matrix _ _ ℂ)) =
      Matrix.toEuclideanLin
        (blockExtract a' n (qsvtDefParityGate a' n U' Φ : Matrix _ _ ℂ)) := by
    refine hH.eigenvectorBasis.toBasis.ext fun j ↦ ?_
    ext y
    exact congrFun (hact j) y
  exact Matrix.toEuclideanLin.injective hlin

/-- Exact polynomial eigenvalue transformation for an exact block-encoding of a Hermitian
contraction `A` (`‖A‖ ≤ 1`). -/
theorem blockExtract_qsvtDefParityGate_of_hermitian {a n : ℕ} (U : Gate (a + n))
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA : A.IsHermitian)
    (hB : blockExtract a n (U : Matrix _ _ ℂ) = A)
    {d : ℕ} (Φ : Fin (d + 1) → ℝ) (P : ℂ[X])
    (hP : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspEval Φ x 0 0 = P.eval (x : ℂ)) :
    blockExtract a n (qsvtDefParityGate a n U Φ : Matrix _ _ ℂ) = Polynomial.aeval A P := by
  have hAnorm : ‖A‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ← hB]
    exact l2OpNorm_blockExtract_gate_le_one a n U
  have hact : ∀ j : Fin n → Bool,
      blockExtract a n (qsvtDefParityGate a n U Φ : Matrix _ _ ℂ) *ᵥ
        (hA.eigenvectorBasis j).ofLp =
      Polynomial.aeval A P *ᵥ (hA.eigenvectorBasis j).ofLp := by
    intro j
    set v := hA.eigenvectorBasis j
    set ev := hA.eigenvalues j
    have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j
    have hAv : A *ᵥ v.ofLp = (ev : ℂ) • v.ofLp := by
      simpa [v, ev] using hA.mulVec_eigenvectorBasis j
    have hev_mem : ev ∈ Set.Icc (-1 : ℝ) 1 := by
      have habs : |ev| ≤ 1 := by
        have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ = |ev| := by
          have hvA : Matrix.toEuclideanCLM (𝕜 := ℂ) A v = (ev : ℂ) • v := by
            ext z; exact congrFun hAv z
          rw [hvA, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv_norm, mul_one]
        calc |ev| = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ := h1.symm
          _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖A‖ * 1 := by rw [Matrix.l2_opNorm_toEuclideanCLM, hv_norm]
          _ ≤ 1 := by linarith
      exact abs_le.mp habs
    have hev_sq_le : ev ^ 2 ≤ 1 := by nlinarith [hev_mem.1, hev_mem.2]
    set v0 : Qubits (a + n) := zeroAncState a n v
    set s : ℝ := Real.sqrt (1 - ev ^ 2)
    have hs_sq : s ^ 2 = 1 - ev ^ 2 := Real.sq_sqrt (by linarith)
    set remL : Qubits (a + n) := ancNonZeroPart a n (unitaryEquiv U v0)
    set remR : Qubits (a + n) := ancNonZeroPart a n (unitaryEquiv (star U) v0)
    have hzeroL : ancZeroPart a n (unitaryEquiv U v0) = (ev : ℂ) • v0 := by
      rw [ancZeroPart_unitaryEquiv_zeroAncState, hB]
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) A v = (ev : ℂ) • v := by
        ext z; exact congrFun hAv z
      rw [h1, zeroAncState_smul]
    have hzeroR : ancZeroPart a n (unitaryEquiv (star U) v0) = (ev : ℂ) • v0 := by
      rw [ancZeroPart_unitaryEquiv_zeroAncState]
      have hBs : blockExtract a n ((star U : Gate (a + n)) : Matrix _ _ ℂ) = A := by
        rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, ← blockExtract_conjTranspose, hB,
          hA.eq]
      rw [hBs]
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) A v = (ev : ℂ) • v := by
        ext z; exact congrFun hAv z
      rw [h1, zeroAncState_smul]
    have hremL_sq : ‖remL‖ ^ 2 = 1 - ev ^ 2 := by
      have hpyth : ‖ancZeroPart a n (unitaryEquiv U v0)‖ ^ 2 + ‖remL‖ ^ 2 =
          ‖unitaryEquiv U v0‖ ^ 2 := norm_sq_ancZeroPart_add_ancNonZeroPart a n (unitaryEquiv U v0)
      have hnormU : ‖unitaryEquiv U v0‖ = 1 := by
        rw [(unitaryEquiv U).norm_map, norm_zeroAncState, hv_norm]
      have hz : ‖ancZeroPart a n (unitaryEquiv U v0)‖ ^ 2 = ev ^ 2 := by
        rw [hzeroL, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_zeroAncState, hv_norm,
          mul_one, sq_abs]
      rw [hnormU, one_pow] at hpyth
      linarith
    have hremR_sq : ‖remR‖ ^ 2 = 1 - ev ^ 2 := by
      have hpyth : ‖ancZeroPart a n (unitaryEquiv (star U) v0)‖ ^ 2 + ‖remR‖ ^ 2 =
          ‖unitaryEquiv (star U) v0‖ ^ 2 :=
        norm_sq_ancZeroPart_add_ancNonZeroPart a n (unitaryEquiv (star U) v0)
      have hnormU : ‖unitaryEquiv (star U) v0‖ = 1 := by
        rw [(unitaryEquiv (star U)).norm_map, norm_zeroAncState, hv_norm]
      have hz : ‖ancZeroPart a n (unitaryEquiv (star U) v0)‖ ^ 2 = ev ^ 2 := by
        rw [hzeroR, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_zeroAncState, hv_norm,
          mul_one, sq_abs]
      rw [hnormU, one_pow] at hpyth
      linarith
    set wL : Qubits (a + n) := if s = 0 then 0 else ((s⁻¹ : ℝ) : ℂ) • remL
    set wR : Qubits (a + n) := if s = 0 then 0 else ((s⁻¹ : ℝ) : ℂ) • remR
    have hUv0 : unitaryEquiv U v0 = (ev : ℂ) • v0 + (s : ℂ) • wL := by
      rw [← ancZeroPart_add_ancNonZeroPart a n (unitaryEquiv U v0), hzeroL]
      change (ev : ℂ) • v0 + remL = (ev : ℂ) • v0 + (s : ℂ) • wL
      congr 1
      by_cases hs0 : s = 0
      · have h0 : remL = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hremL_sq, ← hs_sq, hs0]; norm_num))
        simp [wL, hs0, h0]
      · simp only [wL, hs0, ↓reduceIte, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0,
          Complex.ofReal_one, one_smul]
    have hUsv0 : unitaryEquiv (star U) v0 = (ev : ℂ) • v0 + (s : ℂ) • wR := by
      rw [← ancZeroPart_add_ancNonZeroPart a n (unitaryEquiv (star U) v0), hzeroR]
      change (ev : ℂ) • v0 + remR = (ev : ℂ) • v0 + (s : ℂ) • wR
      congr 1
      by_cases hs0 : s = 0
      · have h0 : remR = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hremR_sq, ← hs_sq, hs0]; norm_num))
        simp [wR, hs0, h0]
      · simp only [wR, hs0, ↓reduceIte, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0,
          Complex.ofReal_one, one_smul]
    have hUswL : unitaryEquiv (star U) wL = (s : ℂ) • v0 - (ev : ℂ) • wR := by
      by_cases hs0 : s = 0
      · simp [wL, wR, hs0]
      · have h1 := congrArg (unitaryEquiv (star U)) hUv0
        rw [← unitaryEquiv_mul, Unitary.star_mul_self, unitaryEquiv_one, map_add, map_smul,
          map_smul, hUsv0] at h1
        have h2 : (s : ℂ) • unitaryEquiv (star U) wL =
            (s : ℂ) • ((s : ℂ) • v0 - (ev : ℂ) • wR) := by
          ext z
          have hz := congrFun (congrArg WithLp.ofLp h1) z
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hz ⊢
          have hs_c : (s : ℂ) ^ 2 = 1 - (ev : ℂ) ^ 2 := by exact_mod_cast hs_sq
          linear_combination hz.symm - v0.ofLp z * hs_c
        exact smul_right_injective (Qubits (a + n)) (Complex.ofReal_ne_zero.mpr hs0) h2
    have hUwR : unitaryEquiv U wR = (s : ℂ) • v0 - (ev : ℂ) • wL := by
      by_cases hs0 : s = 0
      · simp [wL, wR, hs0]
      · have h1 := congrArg (unitaryEquiv U) hUsv0
        rw [← unitaryEquiv_mul, Unitary.mul_star_self, unitaryEquiv_one, map_add, map_smul,
          map_smul, hUv0] at h1
        have h2 : (s : ℂ) • unitaryEquiv U wR = (s : ℂ) • ((s : ℂ) • v0 - (ev : ℂ) • wL) := by
          ext z
          have hz := congrFun (congrArg WithLp.ofLp h1) z
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hz ⊢
          have hs_c : (s : ℂ) ^ 2 = 1 - (ev : ℂ) ^ 2 := by exact_mod_cast hs_sq
          linear_combination hz.symm - v0.ofLp z * hs_c
        exact smul_right_injective (Qubits (a + n)) (Complex.ofReal_ne_zero.mpr hs0) h2
    have hwL : InAncNonZero a n wL := by
      by_cases hs0 : s = 0
      · simp [wL, hs0, inAncNonZero_zero]
      · simp only [wL, hs0, ↓reduceIte]
        exact inAncNonZero_smul _ (inAncNonZero_ancNonZeroPart a n _)
    have hwR : InAncNonZero a n wR := by
      by_cases hs0 : s = 0
      · simp [wR, hs0, inAncNonZero_zero]
      · simp only [wR, hs0, ↓reduceIte]
        exact inAncNonZero_smul _ (inAncNonZero_ancNonZeroPart a n _)
    have hqsvt := qsvtDefParityGate_subspace U ev v0 wR v0 wL
      (inAncZero_zeroAncState a n v) hwR (inAncZero_zeroAncState a n v) hwL
      hUv0 hUwR hUsv0 hUswL Φ
    have haeval : ∀ Q : ℂ[X], Polynomial.aeval A Q *ᵥ v.ofLp = Q.eval (ev : ℂ) • v.ofLp := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q ihp ihq =>
        rw [map_add, Matrix.add_mulVec, ihp, ihq, Polynomial.eval_add, add_smul]
      | monomial k c =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          Polynomial.eval_monomial]
        have hpow : ∀ m : ℕ, (A ^ m) *ᵥ v.ofLp = ((ev : ℂ) ^ m) • v.ofLp := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hAv, smul_smul,
              pow_succ', mul_comm]
        rw [smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow k, smul_smul]
    rw [haeval P, ← hP ev hev_mem]
    ext y
    rw [blockExtract_mulVec]
    have hy := congrFun (congrArg WithLp.ofLp hqsvt) (zeroAncEmbed a n y)
    have hzeroW : (if d % 2 = 0 then wR else wL).ofLp (zeroAncEmbed a n y) = 0 := by
      split_ifs
      · exact hwR _ (by simp)
      · exact hwL _ (by simp)
    simp only [unitaryEquiv_apply, ite_self, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hzeroW, mul_zero, add_zero, v0, zeroAncState_zeroAncEmbed] at hy
    simpa using hy
  have hlin : Matrix.toEuclideanLin
      (blockExtract a n (qsvtDefParityGate a n U Φ : Matrix _ _ ℂ)) =
      Matrix.toEuclideanLin (Polynomial.aeval A P) := by
    refine hA.eigenvectorBasis.toBasis.ext fun j ↦ ?_
    ext y
    exact congrFun (hact j) y
  exact Matrix.toEuclideanLin.injective hlin

/-- Base case of `qsvtDefParityGate` at degree `0`. -/
theorem qsvtDefParityGate_zero (a n : ℕ) (U : Gate (a + n)) (Φ : Fin 1 → ℝ) :
    qsvtDefParityGate a n U Φ = projPhaseGate a n (Φ 0) := by rfl

/-- Step equation of `qsvtDefParityGate` at degree `d + 1`. -/
theorem qsvtDefParityGate_succ (a n : ℕ) (U : Gate (a + n)) {d : ℕ} (Φ : Fin (d + 2) → ℝ) :
    qsvtDefParityGate a n U Φ =
      projPhaseGate a n (Φ 0) * (if d % 2 = 0 then U else star U) *
        qsvtDefParityGate a n U (fun i ↦ Φ i.succ) := by rfl

/-- Right-peeling identity for `qsvtDefParityGate`: peeling off the rightmost `U * R_{Φ (d+1)}`
turns the remaining degree-`d` sequence on `U` into a degree-`d` sequence on `star U`. -/
theorem qsvtDefParityGate_eq_star_mul (a n : ℕ) (U : Gate (a + n)) :
    ∀ {d : ℕ} (Φ : Fin (d + 2) → ℝ),
      qsvtDefParityGate a n U Φ =
        qsvtDefParityGate a n (star U) (fun i ↦ Φ i.castSucc) * U *
          projPhaseGate a n (Φ (Fin.last (d + 1)))
  | 0, Φ => by
    simp only [qsvtDefParityGate_succ, qsvtDefParityGate_zero, Nat.zero_mod, ↓reduceIte]
    rfl
  | m + 1, Φ => by
    rw [qsvtDefParityGate_succ, qsvtDefParityGate_eq_star_mul a n U (fun i ↦ Φ i.succ),
      qsvtDefParityGate_succ]
    have hgate : (if (m + 1) % 2 = 0 then U else star U) =
        (if m % 2 = 0 then star U else star (star U)) := by
      rw [star_star]
      by_cases hm : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        simp [hm, hm1]
      · have hm1 : (m + 1) % 2 = 0 := by omega
        simp [hm, hm1]
    have htail : (fun i : Fin (m + 1) ↦ Φ i.succ.castSucc) =
        (fun i : Fin (m + 1) ↦ Φ i.castSucc.succ) := by ext i; rfl
    rw [hgate, htail]
    simp only [mul_assoc]
    rfl

end Papers.arxiv_2107_10764
