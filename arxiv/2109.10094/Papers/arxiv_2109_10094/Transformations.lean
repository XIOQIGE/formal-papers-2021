module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Raja, Sumukha Bharadwaj G V, "On the
   Hardness of the Determinant: Sum of Regular Set-Multilinear Circuits", arXiv:2109.10094,
   https://arxiv.org/abs/2109.10094. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10094.Defs

/-!
# Structural Transformations on Regular Set-Multilinear Circuits

This module formalizes the structural circuit transformations and composition lemmas from
`arXiv:2109.10094`:

* **Reversal Lemma (Lemma 1, `lem:reverse`, `main.tex:253-257`)**: Swapping the left and right
  inputs of every multiplication gate transforms a regular set-multilinear circuit w.r.t. `σ`
  into one w.r.t. `RegInterval.revPerm σ` computing the exact same commutative polynomial with
  identical `size` and `innerSize`.
* **Composition Lemma for 2 and `k` circuits (Lemma 2, `lem:composition`, `main.tex:287-290`,
  and Lemma 3, `main.tex:349-351`)**: Permuting row indices `x_{i, j} ↦ x_{τ(i), j}` composes
  each ordering permutation `σ_r` with `τ` (`τ * σ_r`), leaves `size` and `innerSize` unchanged,
  and multiplies the determinant by `Equiv.Perm.sign τ`. We prove:
  1. `lemma3_literal_counterexample`: over `ℚ` for `n = 2`, the literal statement of Lemma 3
     (`main.tex:349-351`, omitting the `sgn(τ)` sign correction) produces `-DET_2 ≠ DET_2`.
  2. Exact signed composition (`composition_lemma_two_signed`, `composition_lemma_k_signed`),
     root-scaled composition (`composition_lemma_two_root_scaled`, `innerSize ≤ s + 1`), and
     summand-scaled literal sum-of-regular composition (`composition_lemma_two`,
     `composition_lemma_k`).
* **Merging Same-Ordering Regular Circuits (`sumSamePermRegularCircuits`)**: Combines a nonempty
  list of regular circuits sharing the same permutation `σ` into a single regular circuit w.r.t.
  `σ` using `L.length - 1` addition gates.
* **Size Lower Bound (`sub_one_le_innerSize_of_regular`)**: Every regular set-multilinear circuit
  of degree `d` has at least `d - 1` internal arithmetic gates.

## Main definitions

* `Papers.arxiv_2109_10094.reverseMulCircuit`: swaps children of every multiplication gate.
* `Papers.arxiv_2109_10094.permuteRowsCircuit`: relabels row indices by `τ ∈ S_n`.
* `Papers.arxiv_2109_10094.negateCircuit`, `Papers.arxiv_2109_10094.scaleSignCircuit`: sign
  scaling of an arithmetic circuit.
* `Papers.arxiv_2109_10094.addCircuits`: top-level sum of two arithmetic circuits.

## Main results

* `Papers.arxiv_2109_10094.reversal_lemma`: Lemma 1 (`lem:reverse`, `main.tex:253-257`).
* `Papers.arxiv_2109_10094.composition_lemma_two`,
  `Papers.arxiv_2109_10094.composition_lemma_two_root_scaled`: Lemma 2 (`main.tex:287-290`).
* `Papers.arxiv_2109_10094.lemma3_literal_counterexample`,
  `Papers.arxiv_2109_10094.composition_lemma_k`: Lemma 3 (`main.tex:349-351`) counterexample
  and sharp repair.
* `Papers.arxiv_2109_10094.sumSamePermRegularCircuits`: merging same-order regular circuits.
* `Papers.arxiv_2109_10094.sub_one_le_innerSize_of_regular`: `d - 1 ≤ innerSize` lower bound.
-/

public section

namespace Papers.arxiv_2109_10094

open Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Reversal Lemma (Lemma 1, `lem:reverse`, `main.tex:253-257`) -/

section Reversal

variable {K : Type*} {m d g : ℕ}

/-- Swap the left and right child wires of a multiplication gate, leaving addition and constant
gates unchanged. -/
def reverseMulLine (line : Line (arithSignature K) m g) : Line (arithSignature K) m g :=
  match line with
  | ⟨.const a, wires⟩ => ⟨.const a, wires⟩
  | ⟨.add, wires⟩ => ⟨.add, wires⟩
  | ⟨.mul, wires⟩ => ⟨.mul, fun i ↦ wires i.rev⟩

/-- Reverse the child order of every multiplication gate in an arithmetic program. -/
def reverseMulProgram : {g : ℕ} → Program (arithSignature K) m g → Program (arithSignature K) m g
  | _, .empty => .empty
  | _, .gate p line => .gate (reverseMulProgram p) (reverseMulLine line)

/-- Reverse the child order of every multiplication gate in an arithmetic circuit. -/
def reverseMulCircuit (c : Circuit (arithSignature K) m 1) : Circuit (arithSignature K) m 1 where
  size := c.size
  program := reverseMulProgram c.program
  outputs := c.outputs

/-- Reversing multiplication gates preserves total circuit size. -/
@[simp] theorem size_reverseMulCircuit (c : Circuit (arithSignature K) m 1) :
    (reverseMulCircuit c).size = c.size := by
  rfl

private theorem lines_reverseMulProgram_op (p : Program (arithSignature K) m g) (k : Fin g) :
    ((reverseMulProgram p).lines k).op = (p.lines k).op := by
  induction p with
  | empty => exact k.elim0
  | gate p line ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp only [reverseMulProgram, Program.lines_gate_last, Line.mapWires_op]
      rcases line with ⟨op, wires⟩
      cases op <;> rfl
    · simp only [reverseMulProgram, Program.lines_gate_castSucc, Line.mapWires_op]
      exact ih j

/-- Reversing multiplication gates preserves `innerSize`. -/
@[simp] theorem innerSize_reverseMulCircuit (c : Circuit (arithSignature K) m 1) :
    (reverseMulCircuit c).innerSize = c.innerSize := by
  have h : (reverseMulProgram c.program).innerGates = c.program.innerGates := by
    ext k
    simp [Program.innerGates, lines_reverseMulProgram_op]
  simp [Circuit.innerSize, reverseMulCircuit, h]

private theorem trace_reverseMulProgram [CommSemiring K] (p : Program (arithSignature K) m g)
    (w : Wire m g) :
    (reverseMulProgram p).trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w =
      p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    induction w using Wire.lastCases with
    | castSucc w =>
      simp only [reverseMulProgram, Program.trace_gate_castSucc]
      exact ih w
    | last =>
      change ((reverseMulProgram p).gate (reverseMulLine line)).eval _ _ (Fin.last _) =
        (p.gate line).eval _ _ (Fin.last _)
      rw [Program.eval_gate_last, Program.eval_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const a => rfl
      | add =>
        change (reverseMulProgram p).trace _ _ (wires 0) +
            (reverseMulProgram p).trace _ _ (wires 1) =
          p.trace _ _ (wires 0) + p.trace _ _ (wires 1)
        rw [ih, ih]
      | mul =>
        change (reverseMulProgram p).trace _ _ (wires (0 : Fin 2).rev) *
            (reverseMulProgram p).trace _ _ (wires (1 : Fin 2).rev) =
          p.trace _ _ (wires 0) * p.trace _ _ (wires 1)
        rw [ih, ih, show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl, mul_comm]

/-- Reversing multiplication gates preserves the commutative polynomial computed by a circuit. -/
@[simp] theorem polynomial_reverseMulCircuit [CommSemiring K]
    (c : Circuit (arithSignature K) m 1) :
    (reverseMulCircuit c).polynomial 0 = c.polynomial 0 :=
  trace_reverseMulProgram c.program (c.outputs 0)

private theorem wireInterval_reverseMulProgram (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (p : Program (arithSignature K) m g) (w : Wire m g) :
    wireInterval blk (RegInterval.revPerm σ) (reverseMulProgram p) w =
      (wireInterval blk σ p w).map RegInterval.rev := by
  induction p with
  | empty =>
    cases w with
    | input k => simp [reverseMulProgram, wireInterval_input]
    | gate k => exact k.elim0
  | gate p line ih =>
    induction w using Wire.lastCases with
    | castSucc w =>
      simp only [reverseMulProgram, wireInterval_gate_castSucc]
      exact ih w
    | last =>
      rw [reverseMulProgram, wireInterval_gate_last, wireInterval_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const a => simp [reverseMulLine]
      | add =>
        simp only [reverseMulLine, regIntervalInterp_add, Function.comp_apply, ih]
        cases wireInterval blk σ p (wires 0) with
        | none => rfl
        | some I₁ =>
          cases wireInterval blk σ p (wires 1) with
          | none => rfl
          | some I₂ =>
            simp only [Option.map_some]
            by_cases heq : I₁ = I₂
            · subst heq
              simp
            · have hne : I₁.rev ≠ I₂.rev := fun h ↦ heq (RegInterval.rev_injective h)
              simp [heq, hne]
      | mul =>
        simp only [reverseMulLine, regIntervalInterp_mul, Function.comp_apply, ih]
        rw [show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl]
        cases wireInterval blk σ p (wires 0) with
        | none =>
          cases wireInterval blk σ p (wires 1) <;> rfl
        | some I₁ =>
          cases wireInterval blk σ p (wires 1) with
          | none => rfl
          | some I₂ =>
            simp only [Option.map_some]
            exact RegInterval.append?_rev_eq I₁ I₂

/-- Reversing multiplication gates turns a regular set-multilinear circuit w.r.t. `σ` into one
w.r.t. `RegInterval.revPerm σ`. -/
theorem isRegularSetMultilinear_reverseMulCircuit {blk : Fin m → Fin d} {σ : Equiv.Perm (Fin d)}
    {c : Circuit (arithSignature K) m 1} (hc : IsRegularSetMultilinear blk σ c) :
    IsRegularSetMultilinear blk (RegInterval.revPerm σ) (reverseMulCircuit c) := by
  refine ⟨isRegularProgram_of_forall fun k ↦ ?_, ?_⟩
  · change (wireInterval blk (RegInterval.revPerm σ) (reverseMulProgram c.program) (.gate k)).isSome
    rw [wireInterval_reverseMulProgram]
    cases h : wireInterval blk σ c.program (.gate k) with
    | none =>
      have := hc.1.gate_isSome k
      simp [h] at this
    | some I => simp
  · change wireInterval blk (RegInterval.revPerm σ) (reverseMulProgram c.program) (c.outputs 0) = _
    rw [wireInterval_reverseMulProgram, hc.2]
    simp

/-- **Lemma 1 (Reversal Lemma, `lem:reverse`, `main.tex:253-257`)**: For any regular
set-multilinear circuit `C` w.r.t. `σ ∈ S_n` computing a polynomial `f ∈ K[X]`, there exists a
regular set-multilinear circuit `C_rev` w.r.t. `RegInterval.revPerm σ` computing the same
commutative polynomial `f`, with identical `size` and `innerSize`. -/
theorem reversal_lemma [CommSemiring K] {n : ℕ} (C : RegularCircuit K n) :
    ∃ C_rev : RegularCircuit K n,
      C_rev.perm = RegInterval.revPerm C.perm ∧
      C_rev.circuit.polynomial 0 = C.circuit.polynomial 0 ∧
      C_rev.circuit.size = C.circuit.size ∧
      C_rev.circuit.innerSize = C.circuit.innerSize :=
  ⟨⟨RegInterval.revPerm C.perm, reverseMulCircuit C.circuit,
      isRegularSetMultilinear_reverseMulCircuit C.isRegular⟩,
    rfl, polynomial_reverseMulCircuit C.circuit, rfl, innerSize_reverseMulCircuit C.circuit⟩

end Reversal

/-! ### Row-Permutation, Sign Scaling, Circuit Addition, and Composition Lemmas -/

section Composition

variable {K : Type*}

/-- Relabel matrix variables by permuting row indices: `x_{i, j} ↦ x_{τ i, j}`. -/
def rowPermMap (n : ℕ) (τ : Equiv.Perm (Fin n)) (k : Fin (n * n)) : Fin (n * n) :=
  let rc := finProdFinEquiv.symm k
  finProdFinEquiv (τ rc.1, rc.2)

@[simp] theorem rowPermMap_finProdFinEquiv (n : ℕ) (τ : Equiv.Perm (Fin n)) (i j : Fin n) :
    rowPermMap n τ (finProdFinEquiv (i, j)) = finProdFinEquiv (τ i, j) := by
  simp [rowPermMap]

@[simp] theorem rowBlock_rowPermMap (n : ℕ) (τ : Equiv.Perm (Fin n)) (k : Fin (n * n)) :
    rowBlock n (rowPermMap n τ k) = τ (rowBlock n k) := by
  rcases finProdFinEquiv.surjective k with ⟨⟨i, j⟩, rfl⟩
  simp [rowPermMap]

/-- Substitute `x_{τ i, j}` for `x_{i, j}` in an arithmetic circuit on `n × n` matrix variables. -/
def permuteRowsCircuit {n : ℕ} (τ : Equiv.Perm (Fin n))
    (c : Circuit (arithSignature K) (n * n) 1) : Circuit (arithSignature K) (n * n) 1 :=
  c.mapInputs (rowPermMap n τ)

@[simp] theorem size_permuteRowsCircuit {n : ℕ} (τ : Equiv.Perm (Fin n))
    (c : Circuit (arithSignature K) (n * n) 1) :
    (permuteRowsCircuit τ c).size = c.size := by
  rfl

private theorem lines_mapInputs_op {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) (k : Fin g) :
    ((p.mapInputs f).lines k).op = (p.lines k).op := by
  induction p with
  | empty => exact k.elim0
  | gate p line ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp
    · simp only [Program.mapInputs_gate, Program.lines_gate_castSucc, Line.mapWires_op]
      exact ih j

@[simp] theorem innerSize_permuteRowsCircuit {n : ℕ} (τ : Equiv.Perm (Fin n))
    (c : Circuit (arithSignature K) (n * n) 1) :
    (permuteRowsCircuit τ c).innerSize = c.innerSize := by
  have h : (c.program.mapInputs (rowPermMap n τ)).innerGates = c.program.innerGates := by
    ext k
    simp [Program.innerGates, lines_mapInputs_op]
  simp [Circuit.innerSize, permuteRowsCircuit, h]

/-- Substituting `x_{τ i, j}` for `x_{i, j}` in `c` applies `MvPolynomial.rename (rowPermMap n τ)`
to `c.polynomial 0`. -/
theorem polynomial_permuteRowsCircuit [CommSemiring K] {n : ℕ} (τ : Equiv.Perm (Fin n))
    (c : Circuit (arithSignature K) (n * n) 1) :
    (permuteRowsCircuit τ c).polynomial 0 =
      MvPolynomial.rename (rowPermMap n τ) (c.polynomial 0) := by
  rw [permuteRowsCircuit, Circuit.polynomial, Circuit.eval_mapInputs,
    MvPolynomial.rename_eq_aeval, Circuit.aeval_polynomial_mvPolynomial]

/-- Applying `rowPermMap n τ` to the generic determinant multiplies it by `Equiv.Perm.sign τ`. -/
theorem rename_rowPermMap_det [CommRing K] {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename (rowPermMap n τ) (genericMatrix K n).det =
      Equiv.Perm.sign τ • (genericMatrix K n).det := by
  have hsub : (MvPolynomial.rename (rowPermMap n τ)).mapMatrix (genericMatrix K n) =
      (genericMatrix K n).submatrix τ id := by
    ext i j
    simp [genericMatrix]
  rw [AlgHom.map_det, hsub, Matrix.det_permute, Units.smul_def, zsmul_eq_mul]

/-- Permuting rows by `τ` maps a regular set-multilinear circuit w.r.t. `σ` to one w.r.t.
`τ * σ`, preserving `size` and `innerSize`. -/
theorem isRegularSetMultilinear_permuteRowsCircuit {n : ℕ} {τ σ : Equiv.Perm (Fin n)}
    {c : Circuit (arithSignature K) (n * n) 1}
    (hc : IsRegularSetMultilinear (rowBlock n) σ c) :
    IsRegularSetMultilinear (rowBlock n) (τ * σ) (permuteRowsCircuit τ c) := by
  have hf : ∀ k : Fin (n * n),
      (τ * σ).symm (rowBlock n (rowPermMap n τ k)) = σ.symm (rowBlock n k) := fun k ↦ by
    simp only [rowBlock_rowPermMap, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
      Equiv.symm_apply_apply]
  refine ⟨isRegularProgram_of_forall fun k ↦ ?_, ?_⟩
  · have h := wireInterval_mapInputs (rowPermMap n τ) hf c.program (.gate k)
    change (wireInterval (rowBlock n) (τ * σ)
      (c.program.mapInputs (rowPermMap n τ))
      ((.gate k : Wire (n * n) c.size).mapInputs (rowPermMap n τ))).isSome
    rw [h]
    exact hc.1.gate_isSome k
  · change wireInterval (rowBlock n) (τ * σ)
      (c.program.mapInputs (rowPermMap n τ)) ((c.outputs 0).mapInputs (rowPermMap n τ)) = _
    rw [wireInterval_mapInputs (rowPermMap n τ) hf c.program (c.outputs 0)]
    exact hc.2

/-- Apply row permutation `τ` to a `RegularCircuit K n`, producing a `RegularCircuit K n` w.r.t.
`τ * C.perm` of identical size. -/
def RegularCircuit.permuteRows {n : ℕ} (τ : Equiv.Perm (Fin n)) (C : RegularCircuit K n) :
    RegularCircuit K n where
  perm := τ * C.perm
  circuit := permuteRowsCircuit τ C.circuit
  isRegular := isRegularSetMultilinear_permuteRowsCircuit C.isRegular

@[simp] theorem RegularCircuit.permuteRows_perm {n : ℕ} (τ : Equiv.Perm (Fin n))
    (C : RegularCircuit K n) : (C.permuteRows τ).perm = τ * C.perm := by
  rfl

@[simp] theorem RegularCircuit.size_permuteRows {n : ℕ} (τ : Equiv.Perm (Fin n))
    (C : RegularCircuit K n) : (C.permuteRows τ).circuit.size = C.circuit.size := by
  rfl

@[simp] theorem RegularCircuit.innerSize_permuteRows {n : ℕ} (τ : Equiv.Perm (Fin n))
    (C : RegularCircuit K n) : (C.permuteRows τ).circuit.innerSize = C.circuit.innerSize :=
  innerSize_permuteRowsCircuit τ C.circuit

/-- Multiply a circuit's output by `-1` using one `.const (-1)` gate and one `.mul` gate. -/
def negateCircuit [CommRing K] {m : ℕ} (c : Circuit (arithSignature K) m 1) :
    Circuit (arithSignature K) m 1 where
  size := c.size + 2
  program :=
    let p₁ := c.program.gate ⟨.const (-1 : K), Fin.elim0⟩
    p₁.gate ⟨.mul, fun i ↦ if i = 0 then .gate (Fin.last c.size) else (c.outputs 0).castSucc⟩
  outputs := fun _ ↦ .gate (Fin.last (c.size + 1))

theorem size_negateCircuit [CommRing K] {m : ℕ} (c : Circuit (arithSignature K) m 1) :
    (negateCircuit c).size = c.size + 2 := by
  rfl

theorem innerSize_negateCircuit [CommRing K] {m : ℕ} (c : Circuit (arithSignature K) m 1) :
    (negateCircuit c).innerSize = c.innerSize + 1 := by
  change ((c.program.gate ⟨.const (-1 : K), Fin.elim0⟩).gate _).innerGates.card = _
  rw [card_innerGates_gate_mul, card_innerGates_gate_const]
  rfl

theorem polynomial_negateCircuit [CommRing K] {m : ℕ} (c : Circuit (arithSignature K) m 1) :
    (negateCircuit c).polynomial 0 = -(c.polynomial 0) := by
  change ((c.program.gate ⟨.const (-1 : K), Fin.elim0⟩).gate _).eval _ _ (Fin.last _) = _
  rw [Program.eval_gate_last]
  change (c.program.gate ⟨.const (-1 : K), Fin.elim0⟩).trace _ _ (.gate (Fin.last c.size)) *
      (c.program.gate ⟨.const (-1 : K), Fin.elim0⟩).trace _ _ (c.outputs 0).castSucc = _
  rw [Program.trace_gate_castSucc]
  have hconst : (c.program.gate ⟨.const (-1 : K), Fin.elim0⟩).trace
      (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X (.gate (Fin.last c.size)) =
      MvPolynomial.C (-1 : K) := by
    change (c.program.gate _).eval _ _ (Fin.last c.size) = _
    rw [Program.eval_gate_last]
    rfl
  rw [hconst, map_neg, map_one, neg_one_mul]
  rfl

theorem isRegularSetMultilinear_negateCircuit [CommRing K] {m d : ℕ} {blk : Fin m → Fin d}
    {σ : Equiv.Perm (Fin d)} {c : Circuit (arithSignature K) m 1}
    (hc : IsRegularSetMultilinear blk σ c) :
    IsRegularSetMultilinear blk σ (negateCircuit c) := by
  let p₁ := c.program.gate ⟨.const (-1 : K), Fin.elim0⟩
  have hp₁ : IsRegularProgram blk σ p₁ :=
    isRegularProgram_gate_iff.mpr ⟨hc.1, by simp⟩
  have hc1 : wireInterval blk σ p₁ (.gate (Fin.last c.size)) = some .empty := by
    rw [wireInterval_gate_last]
    simp
  have hc2 : wireInterval blk σ p₁ (c.outputs 0).castSucc = some (RegInterval.full d) := by
    rw [wireInterval_gate_castSucc, hc.2]
  have hlast : regIntervalInterp K d .mul
      (wireInterval blk σ p₁ ∘ fun i : Fin 2 ↦
        if i = 0 then .gate (Fin.last c.size) else (c.outputs 0).castSucc) =
      some (RegInterval.full d) := by
    simp [hc1, hc2]
  refine ⟨isRegularProgram_gate_iff.mpr ⟨hp₁, by rw [hlast]; rfl⟩, ?_⟩
  change wireInterval blk σ (p₁.gate _) (.gate (Fin.last (c.size + 1))) = _
  rw [wireInterval_gate_last, hlast]

/-- Scale a circuit by a sign `s : ℤˣ` (identity when `s = 1`, `negateCircuit` when `s = -1`). -/
def scaleSignCircuit [CommRing K] {m : ℕ} (s : ℤˣ) (c : Circuit (arithSignature K) m 1) :
    Circuit (arithSignature K) m 1 :=
  if s = 1 then c else negateCircuit c

theorem size_scaleSignCircuit_le [CommRing K] {m : ℕ} (s : ℤˣ)
    (c : Circuit (arithSignature K) m 1) :
    (scaleSignCircuit s c).size ≤ c.size + 2 := by
  unfold scaleSignCircuit
  split_ifs
  · omega
  · rw [size_negateCircuit]

theorem innerSize_scaleSignCircuit_le [CommRing K] {m : ℕ} (s : ℤˣ)
    (c : Circuit (arithSignature K) m 1) :
    (scaleSignCircuit s c).innerSize ≤ c.innerSize + 1 := by
  unfold scaleSignCircuit
  split_ifs
  · omega
  · rw [innerSize_negateCircuit]

theorem polynomial_scaleSignCircuit [CommRing K] {m : ℕ} (s : ℤˣ)
    (c : Circuit (arithSignature K) m 1) :
    (scaleSignCircuit s c).polynomial 0 = s • c.polynomial 0 := by
  unfold scaleSignCircuit
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · rw [ite_eq_right (by decide : (-1 : ℤˣ) ≠ 1), polynomial_negateCircuit]
    simp

theorem isRegularSetMultilinear_scaleSignCircuit [CommRing K] {m d : ℕ} {blk : Fin m → Fin d}
    {σ : Equiv.Perm (Fin d)} (s : ℤˣ) {c : Circuit (arithSignature K) m 1}
    (hc : IsRegularSetMultilinear blk σ c) :
    IsRegularSetMultilinear blk σ (scaleSignCircuit s c) := by
  unfold scaleSignCircuit
  split_ifs
  · exact hc
  · exact isRegularSetMultilinear_negateCircuit hc

/-- Combine two arithmetic circuits on the same inputs with a single top-level addition gate. -/
def addCircuits {m : ℕ} (c₁ c₂ : Circuit (arithSignature K) m 1) :
    Circuit (arithSignature K) m 1 where
  size := c₁.size + c₂.size + 1
  program :=
    let p₁₂ := c₁.program.append Wire.input c₂.program
    p₁₂.gate ⟨.add, fun i ↦
      if i = 0 then (c₁.outputs 0).castAdd c₂.size
      else Program.appendedWire Wire.input (c₂.outputs 0)⟩
  outputs := fun _ ↦ .gate (Fin.last (c₁.size + c₂.size))

theorem size_addCircuits {m : ℕ} (c₁ c₂ : Circuit (arithSignature K) m 1) :
    (addCircuits c₁ c₂).size = c₁.size + c₂.size + 1 := by
  rfl

theorem innerSize_addCircuits {m : ℕ} (c₁ c₂ : Circuit (arithSignature K) m 1) :
    (addCircuits c₁ c₂).innerSize = c₁.innerSize + c₂.innerSize + 1 := by
  change ((c₁.program.append Wire.input c₂.program).gate _).innerGates.card = _
  rw [card_innerGates_gate_add, card_innerGates_append]
  rfl

theorem polynomial_addCircuits [CommSemiring K] {m : ℕ}
    (c₁ c₂ : Circuit (arithSignature K) m 1) :
    (addCircuits c₁ c₂).polynomial 0 = c₁.polynomial 0 + c₂.polynomial 0 := by
  change ((c₁.program.append Wire.input c₂.program).gate _).eval _ _ (Fin.last _) = _
  rw [Program.eval_gate_last]
  change (c₁.program.append Wire.input c₂.program).trace _ _ ((c₁.outputs 0).castAdd c₂.size) +
      (c₁.program.append Wire.input c₂.program).trace _ _
        (Program.appendedWire Wire.input (c₂.outputs 0)) = _
  rw [Program.trace_append_castAdd, Program.trace_append_appendedWire]
  rfl

private theorem isRegularProgram_append {m d g₁ g₂ : ℕ} {blk : Fin m → Fin d}
    {σ : Equiv.Perm (Fin d)} {p₁ : Program (arithSignature K) m g₁}
    {p₂ : Program (arithSignature K) m g₂}
    (hp₁ : IsRegularProgram blk σ p₁) (hp₂ : IsRegularProgram blk σ p₂) :
    IsRegularProgram blk σ (p₁.append Wire.input p₂) := by
  refine isRegularProgram_of_forall fun k ↦ ?_
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
  · have hcast : (Wire.gate (Fin.castAdd g₂ j) : Wire m (g₁ + g₂)) =
        (Wire.gate j : Wire m g₁).castAdd g₂ := rfl
    rw [hcast, wireInterval_append_castAdd]
    exact hp₁.gate_isSome j
  · have happ : (Wire.gate (Fin.natAdd g₁ j) : Wire m (g₁ + g₂)) =
        Program.appendedWire (g₂ := g₂) Wire.input (.gate j) := rfl
    rw [happ, wireInterval_append_appendedWire]
    exact hp₂.gate_isSome j

/-- Adding two regular set-multilinear circuits with the SAME ordering `σ` produces a regular
set-multilinear circuit with ordering `σ`. -/
theorem isRegularSetMultilinear_addCircuits {m d : ℕ} {blk : Fin m → Fin d}
    {σ : Equiv.Perm (Fin d)} {c₁ c₂ : Circuit (arithSignature K) m 1}
    (hc₁ : IsRegularSetMultilinear blk σ c₁) (hc₂ : IsRegularSetMultilinear blk σ c₂) :
    IsRegularSetMultilinear blk σ (addCircuits c₁ c₂) := by
  let p₁₂ := c₁.program.append Wire.input c₂.program
  have hp₁₂ : IsRegularProgram blk σ p₁₂ := isRegularProgram_append hc₁.1 hc₂.1
  have h1 : wireInterval blk σ p₁₂ ((c₁.outputs 0).castAdd c₂.size) = some (RegInterval.full d) :=
    (wireInterval_append_castAdd blk σ c₁.program c₂.program (c₁.outputs 0)).trans hc₁.2
  have h2 : wireInterval blk σ p₁₂ (Program.appendedWire Wire.input (c₂.outputs 0)) =
      some (RegInterval.full d) :=
    (wireInterval_append_appendedWire blk σ c₁.program c₂.program (c₂.outputs 0)).trans hc₂.2
  have hlast : regIntervalInterp K d .add
      (wireInterval blk σ p₁₂ ∘ fun i : Fin 2 ↦
        if i = 0 then (c₁.outputs 0).castAdd c₂.size
        else Program.appendedWire Wire.input (c₂.outputs 0)) =
      some (RegInterval.full d) := by
    simp [h1, h2]
  refine ⟨isRegularProgram_gate_iff.mpr ⟨hp₁₂, by rw [hlast]; rfl⟩, ?_⟩
  change wireInterval blk σ (p₁₂.gate _) (.gate (Fin.last (c₁.size + c₂.size))) = _
  rw [wireInterval_gate_last, hlast]

/-- Combine a nonempty list of regular circuits all sharing the SAME permutation `σ` into a
single regular circuit w.r.t. `σ` using `L.length - 1` addition gates. -/
theorem sumSamePermRegularCircuits [CommSemiring K] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ (L : List (RegularCircuit K n)), L ≠ [] → (∀ C ∈ L, C.perm = σ) →
      ∃ C : RegularCircuit K n,
        C.perm = σ ∧
        C.circuit.polynomial 0 = (L.map fun c ↦ c.circuit.polynomial 0).sum ∧
        C.circuit.size = (L.map fun c ↦ c.circuit.size).sum + (L.length - 1) ∧
        C.circuit.innerSize = (L.map fun c ↦ c.circuit.innerSize).sum + (L.length - 1)
  | [], hne, _ => (hne rfl).elim
  | [C], _, hperm =>
    ⟨C, hperm C (by simp), by simp, by simp, by simp⟩
  | C₁ :: C₂ :: rest, _, hperm => by
    obtain ⟨Ctail, ht_perm, ht_poly, ht_size, ht_inner⟩ :=
      sumSamePermRegularCircuits σ (C₂ :: rest) (List.cons_ne_nil _ _)
        (fun C hC ↦ hperm C (List.mem_cons_of_mem _ hC))
    have h1 : C₁.perm = σ := hperm C₁ (List.mem_cons_self ..)
    have hreg : IsRegularSetMultilinear (rowBlock n) σ (addCircuits C₁.circuit Ctail.circuit) :=
      isRegularSetMultilinear_addCircuits (h1 ▸ C₁.isRegular) (ht_perm ▸ Ctail.isRegular)
    refine ⟨⟨σ, addCircuits C₁.circuit Ctail.circuit, hreg⟩, rfl, ?_, ?_, ?_⟩
    · rw [polynomial_addCircuits, ht_poly]
      simp
    · rw [size_addCircuits, ht_size]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
    · rw [innerSize_addCircuits, ht_inner]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- **Lemma 2 (Composition Lemma, signed form, `lem:composition`, `main.tex:287-290`)**:
Applying row permutation `τ` to a sum of two regular set-multilinear circuits computing `DET_n`
gives two regular set-multilinear circuits w.r.t. `τ * σ₁, τ * σ₂` of identical size whose sum
computes `sign τ • DET_n`. -/
theorem composition_lemma_two_signed [CommRing K] {n : ℕ} (C₁ C₂ : RegularCircuit K n)
    (hdet : C₁.circuit.polynomial 0 + C₂.circuit.polynomial 0 = (genericMatrix K n).det)
    (τ : Equiv.Perm (Fin n)) :
    (C₁.permuteRows τ).circuit.polynomial 0 + (C₂.permuteRows τ).circuit.polynomial 0 =
      Equiv.Perm.sign τ • (genericMatrix K n).det := by
  simp only [RegularCircuit.permuteRows, polynomial_permuteRowsCircuit, ← map_add, hdet,
    rename_rowPermMap_det]

/-- **Lemma 2 (Composition Lemma, root-scaled construction of `main.tex:296`)**:
Multiplying the root of `(C₁.permuteRows τ) + (C₂.permuteRows τ)` by `sign τ` computes `DET_n`
with `innerSize ≤ (addCircuits C₁.circuit C₂.circuit).innerSize + 1`. -/
theorem composition_lemma_two_root_scaled [CommRing K] {n : ℕ} (C₁ C₂ : RegularCircuit K n)
    (hdet : C₁.circuit.polynomial 0 + C₂.circuit.polynomial 0 = (genericMatrix K n).det)
    (τ : Equiv.Perm (Fin n)) :
    ∃ C' : Circuit (arithSignature K) (n * n) 1,
      C'.polynomial 0 = (genericMatrix K n).det ∧
      C'.innerSize ≤ (addCircuits C₁.circuit C₂.circuit).innerSize + 1 ∧
      C'.size ≤ (addCircuits C₁.circuit C₂.circuit).size + 2 := by
  let sumC := addCircuits (C₁.permuteRows τ).circuit (C₂.permuteRows τ).circuit
  refine ⟨scaleSignCircuit (Equiv.Perm.sign τ) sumC, ?_, ?_, ?_⟩
  · rw [polynomial_scaleSignCircuit, polynomial_addCircuits,
      composition_lemma_two_signed C₁ C₂ hdet τ, smul_smul, Int.units_mul_self, one_smul]
  · refine (innerSize_scaleSignCircuit_le _ _).trans ?_
    simp [sumC, innerSize_addCircuits]
  · refine (size_scaleSignCircuit_le _ _).trans ?_
    simp [sumC, size_addCircuits]

/-- **Lemma 2 (Composition Lemma, literal sum-of-two-regular form, `main.tex:287-290`)**:
Distributing the `sign τ` factor into each summand yields a literal sum `C₁' + C₂'` of two
regular set-multilinear circuits w.r.t. `τ * σ₁, τ * σ₂` computing `DET_n`, adding at most `1`
inner gate per summand (`0` when `sign τ = 1`). -/
theorem composition_lemma_two [CommRing K] {n : ℕ} (C₁ C₂ : RegularCircuit K n)
    (hdet : C₁.circuit.polynomial 0 + C₂.circuit.polynomial 0 = (genericMatrix K n).det)
    (τ : Equiv.Perm (Fin n)) :
    ∃ C₁' C₂' : RegularCircuit K n,
      C₁'.perm = τ * C₁.perm ∧
      C₂'.perm = τ * C₂.perm ∧
      C₁'.circuit.polynomial 0 + C₂'.circuit.polynomial 0 = (genericMatrix K n).det ∧
      C₁'.circuit.innerSize ≤ C₁.circuit.innerSize + 1 ∧
      C₂'.circuit.innerSize ≤ C₂.circuit.innerSize + 1 := by
  let s := Equiv.Perm.sign τ
  let C₁' : RegularCircuit K n :=
    ⟨τ * C₁.perm, scaleSignCircuit s (C₁.permuteRows τ).circuit,
      isRegularSetMultilinear_scaleSignCircuit s (C₁.permuteRows τ).isRegular⟩
  let C₂' : RegularCircuit K n :=
    ⟨τ * C₂.perm, scaleSignCircuit s (C₂.permuteRows τ).circuit,
      isRegularSetMultilinear_scaleSignCircuit s (C₂.permuteRows τ).isRegular⟩
  refine ⟨C₁', C₂', rfl, rfl, ?_, ?_, ?_⟩
  · simp only [C₁', C₂', polynomial_scaleSignCircuit, ← smul_add,
      composition_lemma_two_signed C₁ C₂ hdet τ, smul_smul, s, Int.units_mul_self, one_smul]
  · exact (innerSize_scaleSignCircuit_le s _).trans (by simp)
  · exact (innerSize_scaleSignCircuit_le s _).trans (by simp)

/-- **Lemma 3 (k-Composition Lemma, signed form, `main.tex:349-351`)**:
Pure row-permutation substitution `x_{i, j} ↦ x_{τ i, j}` on a sum of `k` regular
set-multilinear circuits computing `DET_n` produces `k` regular circuits w.r.t. `τ * σ_r` of
identical sizes whose sum computes `sign τ • DET_n`. -/
theorem composition_lemma_k_signed [CommRing K] {n k : ℕ} (Cs : Fin k → RegularCircuit K n)
    (hdet : ∑ r : Fin k, (Cs r).circuit.polynomial 0 = (genericMatrix K n).det)
    (τ : Equiv.Perm (Fin n)) :
    ∑ r : Fin k, ((Cs r).permuteRows τ).circuit.polynomial 0 =
      Equiv.Perm.sign τ • (genericMatrix K n).det := by
  simp only [RegularCircuit.permuteRows, polynomial_permuteRowsCircuit, ← map_sum, hdet,
    rename_rowPermMap_det]

/-- **Lemma 3 (k-Composition Lemma, repaired with `sign τ` correction, `main.tex:349-351`)**:
Scaling each row-permuted summand by `sign τ` gives a sum of `k` regular set-multilinear circuits
w.r.t. `τ * σ_r` computing `DET_n`, adding at most `1` inner gate per summand (so `sumInnerSize`
increases by at most `k`, and by `0` when `sign τ = 1`). -/
theorem composition_lemma_k [CommRing K] {n k : ℕ} (Cs : Fin k → RegularCircuit K n)
    (hdet : ∑ r : Fin k, (Cs r).circuit.polynomial 0 = (genericMatrix K n).det)
    (τ : Equiv.Perm (Fin n)) :
    ∃ Cs' : Fin k → RegularCircuit K n,
      (∀ r, (Cs' r).perm = τ * (Cs r).perm) ∧
      (∑ r : Fin k, (Cs' r).circuit.polynomial 0 = (genericMatrix K n).det) ∧
      (∀ r, (Cs' r).circuit.innerSize ≤ (Cs r).circuit.innerSize + 1) ∧
      sumInnerSize Cs' ≤ sumInnerSize Cs + k := by
  let s := Equiv.Perm.sign τ
  let Cs' : Fin k → RegularCircuit K n := fun r ↦
    ⟨τ * (Cs r).perm, scaleSignCircuit s ((Cs r).permuteRows τ).circuit,
      isRegularSetMultilinear_scaleSignCircuit s ((Cs r).permuteRows τ).isRegular⟩
  have hpoly : ∑ r : Fin k, (Cs' r).circuit.polynomial 0 = (genericMatrix K n).det := by
    simp only [Cs', polynomial_scaleSignCircuit, ← Finset.smul_sum,
      composition_lemma_k_signed Cs hdet τ, smul_smul, s, Int.units_mul_self, one_smul]
  have hinner : ∀ r, (Cs' r).circuit.innerSize ≤ (Cs r).circuit.innerSize + 1 := fun r ↦
    (innerSize_scaleSignCircuit_le s _).trans (by simp)
  refine ⟨Cs', fun _ ↦ rfl, hpoly, hinner, ?_⟩
  rw [sumInnerSize_eq, sumInnerSize_eq]
  have hsum : ∑ r : Fin k, (Cs' r).circuit.innerSize ≤
      (∑ r : Fin k, (Cs r).circuit.innerSize) + k := by
    calc ∑ r : Fin k, (Cs' r).circuit.innerSize
        ≤ ∑ r : Fin k, ((Cs r).circuit.innerSize + 1) :=
          Finset.sum_le_sum fun r _ ↦ hinner r
      _ = (∑ r : Fin k, (Cs r).circuit.innerSize) + k := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
  omega

/-- Concrete `2 × 2` regular circuit computing `x_{0, 0} * x_{1, 1}` w.r.t. `1 ∈ S_2`. -/
def det2PosTerm (R : Type*) : RegularCircuit R 2 where
  perm := 1
  circuit :=
    ⟨Program.empty.gate ⟨.mul, fun i ↦
        if i = 0 then .input (finProdFinEquiv (0, 0)) else .input (finProdFinEquiv (1, 1))⟩,
      fun _ ↦ .gate (Fin.last 0)⟩
  isRegular := by
    have h1symm : (1 : Equiv.Perm (Fin 2)).symm = 1 := rfl
    have hlast : regIntervalInterp R 2 .mul
        (wireInterval (rowBlock 2) 1 (Program.empty : Program (arithSignature R) (2 * 2) 0) ∘
          fun i : Fin 2 ↦
            if i = 0 then .input (finProdFinEquiv (0, 0)) else .input (finProdFinEquiv (1, 1))) =
        some (RegInterval.full 2) := by
      simp only [regIntervalInterp_mul, Function.comp_apply, ↓reduceIte,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0), wireInterval_input, rowBlock_finProdFinEquiv,
        h1symm, Equiv.Perm.coe_one, id_eq, RegInterval.singleton_eq, RegInterval.append?_range,
        RegInterval.full_of_pos (by decide : 0 < 2)]
      rw [dite_eq_left (by decide)]
      rfl
    refine ⟨isRegularProgram_gate_iff.mpr ⟨isRegularProgram_empty _ _, by rw [hlast]; rfl⟩, ?_⟩
    rw [wireInterval_gate_last, hlast]

@[simp] theorem det2PosTerm_perm (R : Type*) : (det2PosTerm R).perm = 1 := by
  rfl

/-- Concrete `2 × 2` regular circuit computing `- x_{1, 0} * x_{0, 1}` w.r.t. `Equiv.swap 0 1`. -/
def det2NegTerm (R : Type*) [CommRing R] : RegularCircuit R 2 where
  perm := Equiv.swap 0 1
  circuit :=
    let p₁ : Program (arithSignature R) (2 * 2) 1 :=
      Program.empty.gate ⟨.mul, fun i ↦
        if i = 0 then .input (finProdFinEquiv (1, 0)) else .input (finProdFinEquiv (0, 1))⟩
    let p₂ := p₁.gate ⟨.const (-1 : R), Fin.elim0⟩
    ⟨p₂.gate ⟨.mul, fun i ↦ if i = 0 then .gate (Fin.last 1) else .gate (Fin.castSucc 0)⟩,
      fun _ ↦ .gate (Fin.last 2)⟩
  isRegular := by
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let p₁ : Program (arithSignature R) (2 * 2) 1 :=
      Program.empty.gate ⟨.mul, fun i ↦
        if i = 0 then .input (finProdFinEquiv (1, 0)) else .input (finProdFinEquiv (0, 1))⟩
    have hσ1 : σ.symm 1 = 0 := by decide
    have hσ0 : σ.symm 0 = 1 := by decide
    have h1 : wireInterval (rowBlock 2) σ p₁ (.gate (Fin.last 0)) = some (RegInterval.full 2) := by
      rw [wireInterval_gate_last]
      simp only [regIntervalInterp_mul, Function.comp_apply, ↓reduceIte,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0), wireInterval_input, rowBlock_finProdFinEquiv,
        hσ1, hσ0, RegInterval.singleton_eq, RegInterval.append?_range,
        RegInterval.full_of_pos (by decide : 0 < 2)]
      rw [dite_eq_left (by decide)]
      rfl
    have hp₁ : IsRegularProgram (rowBlock 2) σ p₁ :=
      isRegularProgram_gate_iff.mpr ⟨isRegularProgram_empty _ _, by
        rw [← wireInterval_gate_last, h1]; rfl⟩
    let p₂ := p₁.gate ⟨.const (-1 : R), Fin.elim0⟩
    have hp₂ : IsRegularProgram (rowBlock 2) σ p₂ :=
      isRegularProgram_gate_iff.mpr ⟨hp₁, by simp⟩
    have h2c : wireInterval (rowBlock 2) σ p₂ (.gate (Fin.last 1)) = some .empty := by
      rw [wireInterval_gate_last]; simp
    have h2m : wireInterval (rowBlock 2) σ p₂ (.gate (Fin.castSucc 0)) =
        some (RegInterval.full 2) := by
      rw [← Wire.castSucc_gate, wireInterval_gate_castSucc]
      exact h1
    have hlast : regIntervalInterp R 2 .mul
        (wireInterval (rowBlock 2) σ p₂ ∘ fun i : Fin 2 ↦
          if i = 0 then .gate (Fin.last 1) else .gate (Fin.castSucc 0)) =
        some (RegInterval.full 2) := by
      simp only [regIntervalInterp_mul, Function.comp_apply, ↓reduceIte,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0), h2c, h2m, RegInterval.append?_empty_left]
    refine ⟨isRegularProgram_gate_iff.mpr ⟨hp₂, by rw [hlast]; rfl⟩, ?_⟩
    change wireInterval (rowBlock 2) σ (p₂.gate _) (.gate (Fin.last 2)) = _
    rw [wireInterval_gate_last, hlast]

@[simp] theorem det2NegTerm_perm (R : Type*) [CommRing R] :
    (det2NegTerm R).perm = Equiv.swap 0 1 := by
  rfl

/-- The sum `det2PosTerm R + det2NegTerm R` computes `(genericMatrix R 2).det`. -/
theorem det2_sum_eq_det (R : Type*) [CommRing R] :
    (det2PosTerm R).circuit.polynomial 0 + (det2NegTerm R).circuit.polynomial 0 =
      (genericMatrix R 2).det := by
  have hpos : (det2PosTerm R).circuit.polynomial 0 =
      MvPolynomial.X (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) *
        MvPolynomial.X (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))) := by
    rw [Circuit.polynomial, Circuit.eval]
    simp only [det2PosTerm]
    rfl
  have hneg : (det2NegTerm R).circuit.polynomial 0 =
      -(MvPolynomial.X (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) *
        MvPolynomial.X (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)))) := by
    let p₁ : Program (arithSignature R) (2 * 2) 1 :=
      Program.empty.gate ⟨.mul, fun i ↦
        if i = 0 then .input (finProdFinEquiv (1, 0)) else .input (finProdFinEquiv (0, 1))⟩
    let p₂ := p₁.gate ⟨.const (-1 : R), Fin.elim0⟩
    have hp1 : p₁.trace (arithInterpretationWith R MvPolynomial.C) MvPolynomial.X
        (.gate (Fin.last 0)) =
        MvPolynomial.X (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) *
          MvPolynomial.X (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) := by
      rw [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last]
      rfl
    have hp2c : p₂.trace (arithInterpretationWith R MvPolynomial.C) MvPolynomial.X
        (.gate (Fin.last 1)) = MvPolynomial.C (-1 : R) := by
      rw [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last]
      rfl
    have hp2m : p₂.trace (arithInterpretationWith R MvPolynomial.C) MvPolynomial.X
        (.gate (Fin.castSucc 0)) =
        MvPolynomial.X (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) *
          MvPolynomial.X (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) := by
      rw [← Wire.castSucc_gate, Program.trace_gate_castSucc]
      exact hp1
    rw [Circuit.polynomial, Circuit.eval]
    simp only [det2NegTerm]
    change p₂.trace _ _ (.gate (Fin.last 1)) * p₂.trace _ _ (.gate (Fin.castSucc 0)) = _
    rw [hp2c, hp2m, map_neg, map_one, neg_one_mul]
  rw [hpos, hneg, Matrix.det_fin_two]
  simp only [genericMatrix, Matrix.of_apply]
  ring

/-- **Counterexample to the literal statement of Lemma 3 (`main.tex:349-351`)**:
In `main.tex:349-351`, the stated `k`-circuit composition lemma defines `C'` purely as the sum of
the variable-substituted circuits `C_r^{τ(σ_r)}` (omitting the `sign τ` correction from Lemma 2).
For `n = 2`, `k = 2`, `K = ℚ`, and `τ = Equiv.swap 0 1`, the literal variable-substituted sum
computes `-DET_2 ≠ DET_2`. -/
theorem lemma3_literal_counterexample :
    ∃ (Cs : Fin 2 → RegularCircuit ℚ 2) (τ : Equiv.Perm (Fin 2)),
      (Cs 0).perm ≠ (Cs 1).perm ∧
      (∑ r : Fin 2, (Cs r).circuit.polynomial 0 = (genericMatrix ℚ 2).det) ∧
      (∑ r : Fin 2, ((Cs r).permuteRows τ).circuit.polynomial 0 ≠ (genericMatrix ℚ 2).det) := by
  let Cs : Fin 2 → RegularCircuit ℚ 2 := fun r ↦ if r = 0 then det2PosTerm ℚ else det2NegTerm ℚ
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hsum : ∑ r : Fin 2, (Cs r).circuit.polynomial 0 = (genericMatrix ℚ 2).det := by
    rw [Fin.sum_univ_two]
    exact det2_sum_eq_det ℚ
  refine ⟨Cs, τ, ?_, hsum, ?_⟩
  · intro h
    have h0 := Equiv.congr_fun h 0
    simp [Cs] at h0
  · rw [composition_lemma_k_signed Cs hsum τ]
    have hsign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
    rw [hsign, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]
    intro heq
    have heval := congrArg (MvPolynomial.eval
      (fun k : Fin (2 * 2) ↦ if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then
        (1 : ℚ) else 0)) heq
    have hdet1 : MvPolynomial.eval
        (fun k : Fin (2 * 2) ↦ if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then
          (1 : ℚ) else 0) (genericMatrix ℚ 2).det = 1 := by
      rw [Matrix.det_fin_two]
      simp [genericMatrix]
    rw [map_neg, hdet1] at heval
    norm_num at heval

end Composition

/-! ### Degree Lower Bound on `innerSize` and Degenerate-Ring Construction -/

section SizeLowerBound

variable {K : Type*}

/-- Every regular set-multilinear circuit of degree `d` has at least `d - 1` inner gates. -/
theorem sub_one_le_innerSize_of_regular {d : ℕ} (C : RegularCircuit K d) :
    d - 1 ≤ C.circuit.innerSize := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hreg_min : ∀ {g : ℕ} (p : Program (arithSignature K) (d * d) g)
        (w : Wire (d * d) g) (a b : ℕ) (hab : a < b) (hb : b ≤ d),
        wireInterval (rowBlock d) C.perm p w = some (.range a b hab hb) →
        b - a - 1 ≤ (p.innerGates.filter fun k ↦
          match wireInterval (rowBlock d) C.perm p (.gate k) with
          | some (.range x y _ _) => a ≤ x ∧ y ≤ b
          | _ => False).card := by
      intro g p
      induction p with
      | empty =>
        intro w a b hab hb hw
        cases w with
        | input k =>
          simp only [wireInterval_input, RegInterval.singleton_eq, Option.some.injEq,
            RegInterval.range.injEq] at hw
          omega
        | gate k => exact k.elim0
      | @gate g p line ih =>
        intro w a b hab hb hw
        have hsub_cast : ∀ a' b',
            (p.innerGates.filter fun k ↦
              match wireInterval (rowBlock d) C.perm p (.gate k) with
              | some (.range x y _ _) => a' ≤ x ∧ y ≤ b'
              | _ => False).card ≤
            ((p.gate line).innerGates.filter fun k ↦
              match wireInterval (rowBlock d) C.perm (p.gate line) (.gate k) with
              | some (.range x y _ _) => a' ≤ x ∧ y ≤ b'
              | _ => False).card := by
          intro a' b'
          refine Finset.card_le_card_of_injOn Fin.castSucc (fun k hk ↦ ?_)
            (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
          simp only [Finset.mem_coe, Finset.mem_filter, Program.mem_innerGates,
            Program.lines_gate_castSucc, Line.mapWires_op, ← Wire.castSucc_gate,
            wireInterval_gate_castSucc] at hk ⊢
          exact hk
        induction w using Wire.lastCases with
        | castSucc w =>
          rw [wireInterval_gate_castSucc] at hw
          exact (ih w a b hab hb hw).trans (hsub_cast a b)
        | last =>
          have hlast_int := hw
          rw [wireInterval_gate_last] at hw
          rcases line with ⟨op, wires⟩
          cases op with
          | const c =>
            rw [regIntervalInterp_const] at hw
            nomatch hw
          | add =>
            simp only [regIntervalInterp_add, Function.comp_apply] at hw
            cases h0 : wireInterval (rowBlock d) C.perm p (wires 0) with
            | none => simp [h0] at hw
            | some I₁ =>
              cases h1 : wireInterval (rowBlock d) C.perm p (wires 1) with
              | none => simp [h0, h1] at hw
              | some I₂ =>
                simp only [h0, h1] at hw
                split_ifs at hw with heq
                · obtain rfl := Option.some.inj hw
                  exact (ih (wires 0) a b hab hb h0).trans (hsub_cast a b)
          | mul =>
            simp only [regIntervalInterp_mul, Function.comp_apply] at hw
            cases h0 : wireInterval (rowBlock d) C.perm p (wires 0) with
            | none => simp [h0] at hw
            | some I₁ =>
              cases h1 : wireInterval (rowBlock d) C.perm p (wires 1) with
              | none => simp [h0, h1] at hw
              | some I₂ =>
                simp only [h0, h1] at hw
                cases I₁ with
                | empty =>
                  simp only [RegInterval.append?_empty_left, Option.some.injEq] at hw
                  subst hw
                  exact (ih (wires 1) a b hab hb h1).trans (hsub_cast a b)
                | range a₁ b₁ hab₁ hb₁ =>
                  cases I₂ with
                  | empty =>
                    simp only [RegInterval.append?_empty_right, Option.some.injEq] at hw
                    obtain ⟨ha, hb'⟩ := RegInterval.range.inj hw
                    subst a₁ b₁
                    exact (ih (wires 0) a b hab hb h0).trans (hsub_cast a b)
                  | range c₁ e₁ hce₁ he₁ =>
                    rw [RegInterval.append?_range] at hw
                    split_ifs at hw with hbc
                    · obtain hrg := Option.some.inj hw
                      obtain ⟨ha, he⟩ := RegInterval.range.inj hrg
                      subst a₁ e₁ c₁
                      set S₁ := p.innerGates.filter fun k ↦
                        match wireInterval (rowBlock d) C.perm p (.gate k) with
                        | some (.range x y _ _) => a ≤ x ∧ y ≤ b₁
                        | _ => False
                      set S₂ := p.innerGates.filter fun k ↦
                        match wireInterval (rowBlock d) C.perm p (.gate k) with
                        | some (.range x y _ _) => b₁ ≤ x ∧ y ≤ b
                        | _ => False
                      set S := (p.gate ⟨.mul, wires⟩).innerGates.filter fun k ↦
                        match wireInterval (rowBlock d) C.perm (p.gate ⟨.mul, wires⟩) (.gate k) with
                        | some (.range x y _ _) => a ≤ x ∧ y ≤ b
                        | _ => False
                      have hdisj : Disjoint S₁ S₂ := by
                        rw [Finset.disjoint_left]
                        intro k hk1 hk2
                        simp only [S₁, S₂, Finset.mem_filter] at hk1 hk2
                        cases hwk : wireInterval (rowBlock d) C.perm p (.gate k) with
                        | none => simp [hwk] at hk1
                        | some I =>
                          cases I with
                          | empty => simp [hwk] at hk1
                          | range x y hxy _ =>
                            simp only [hwk] at hk1 hk2
                            omega
                      have hsub_u : (S₁ ∪ S₂).map Fin.castSuccEmb ⊆ S := by
                        intro k hk
                        rw [Finset.mem_map] at hk
                        obtain ⟨j, hj, rfl⟩ := hk
                        simp only [S, Finset.mem_filter, Program.mem_innerGates,
                          Fin.castSuccEmb_apply, Program.lines_gate_castSucc, Line.mapWires_op,
                          ← Wire.castSucc_gate, wireInterval_gate_castSucc]
                        rcases Finset.mem_union.mp hj with hj1 | hj2
                        · simp only [S₁, Finset.mem_filter, Program.mem_innerGates] at hj1
                          refine ⟨hj1.1, ?_⟩
                          cases hwk : wireInterval (rowBlock d) C.perm p (.gate j) with
                          | none => simp [hwk] at hj1
                          | some I =>
                            cases I with
                            | empty => simp [hwk] at hj1
                            | range x y _ _ =>
                              simp only [hwk] at hj1 ⊢
                              omega
                        · simp only [S₂, Finset.mem_filter, Program.mem_innerGates] at hj2
                          refine ⟨hj2.1, ?_⟩
                          cases hwk : wireInterval (rowBlock d) C.perm p (.gate j) with
                          | none => simp [hwk] at hj2
                          | some I =>
                            cases I with
                            | empty => simp [hwk] at hj2
                            | range x y _ _ =>
                              simp only [hwk] at hj2 ⊢
                              omega
                      have hlast_mem : Fin.last g ∈ S := by
                        simp only [S, Finset.mem_filter, Program.mem_innerGates,
                          Program.lines_gate_last, Line.mapWires_op, hlast_int]
                        exact ⟨by simp, le_rfl, le_rfl⟩
                      have hlast_not : Fin.last g ∉ (S₁ ∪ S₂).map Fin.castSuccEmb := by simp
                      have hcard_le :
                          (insert (Fin.last g) ((S₁ ∪ S₂).map Fin.castSuccEmb)).card ≤ S.card :=
                        Finset.card_le_card (Finset.insert_subset hlast_mem hsub_u)
                      rw [Finset.card_insert_of_notMem hlast_not, Finset.card_map,
                        Finset.card_union_of_disjoint hdisj] at hcard_le
                      have hle1 : b₁ - a - 1 ≤ S₁.card := ih (wires 0) a b₁ hab₁ hb₁ h0
                      have hle2 : b - b₁ - 1 ≤ S₂.card := ih (wires 1) b₁ b hce₁ he₁ h1
                      omega
    have h := hreg_min C.circuit.program (C.circuit.outputs 0) 0 d hd le_rfl
      (RegInterval.full_of_pos hd ▸ C.isRegular.2)
    exact (by omega : d - 1 ≤ d - 0 - 1).trans (h.trans (Finset.card_filter_le _ _))

/-- Build a minimal regular set-multilinear circuit of degree `d` w.r.t. `1 ∈ S_d` with
`innerSize = d - 1` and `size ≤ max (d - 1) 1` (used in the degenerate subsingleton-ring case). -/
theorem trivial_regular_circuit_of_subsingleton [One K] (d : ℕ) :
    ∃ C : RegularCircuit K d,
      C.perm = 1 ∧
      C.circuit.size ≤ max (d - 1) 1 ∧
      C.circuit.innerSize = d - 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let p₀ : Program (arithSignature K) (0 * 0) 1 := Program.empty.gate ⟨.const 1, Fin.elim0⟩
    let c : Circuit (arithSignature K) (0 * 0) 1 := ⟨p₀, fun _ ↦ .gate (Fin.last 0)⟩
    have hreg : IsRegularSetMultilinear (rowBlock 0) 1 c := by
      refine ⟨isRegularProgram_gate_iff.mpr ⟨isRegularProgram_empty _ _, by simp⟩, ?_⟩
      change wireInterval (rowBlock 0) 1 p₀ (.gate (Fin.last 0)) = _
      rw [wireInterval_gate_last]
      simp
    refine ⟨⟨1, c, hreg⟩, rfl, by simp [c], ?_⟩
    change p₀.innerGates.card = 0
    rw [card_innerGates_gate_const]
    simp [Program.innerGates]
  · have h1symm : (1 : Equiv.Perm (Fin d)).symm = 1 := rfl
    have hbuild : ∀ (k : ℕ) (hk : 0 < k) (hkd : k ≤ d),
        ∃ (g' : ℕ) (p' : Program (arithSignature K) (d * d) g') (w : Wire (d * d) g'),
          g' = k - 1 ∧ p'.innerGates.card = k - 1 ∧
          IsRegularProgram (rowBlock d) 1 p' ∧
          wireInterval (rowBlock d) 1 p' w = some (.range 0 k hk hkd) := by
      intro k hk hkd
      induction k with
      | zero => omega
      | succ k' ih =>
        rcases Nat.eq_zero_or_pos k' with rfl | hk'
        · exact ⟨0, .empty, .input (finProdFinEquiv (⟨0, hd⟩, ⟨0, hd⟩)), rfl,
            by simp [Program.innerGates], isRegularProgram_empty _ _,
            by simp [wireInterval_input, h1symm, RegInterval.singleton_eq]⟩
        · obtain ⟨g₁, p₁, w₁, hg₁, hin₁, hp₁, hw₁⟩ := ih hk' (by omega)
          let inp : Wire (d * d) g₁ := .input (finProdFinEquiv (⟨k', hkd⟩, ⟨0, hd⟩))
          let line : Line (arithSignature K) (d * d) g₁ :=
            ⟨.mul, fun i ↦ if i = 0 then w₁ else inp⟩
          have hinp : wireInterval (rowBlock d) 1 p₁ inp =
              some (RegInterval.singleton ⟨k', hkd⟩) := by
            simp [inp, wireInterval_input, h1symm]
          have hlast : regIntervalInterp K d line.op
              (wireInterval (rowBlock d) 1 p₁ ∘ line.wires) =
              some (.range 0 (k' + 1) (Nat.zero_lt_succ k') hkd) := by
            simp only [line, regIntervalInterp_mul, Function.comp_apply, ↓reduceIte,
              ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hw₁, hinp, RegInterval.singleton_eq,
              RegInterval.append?_range, ↓reduceDIte]
          refine ⟨g₁ + 1, p₁.gate line, .gate (Fin.last g₁), by omega,
            by rw [card_innerGates_gate_mul, hin₁]; omega,
            isRegularProgram_gate_iff.mpr ⟨hp₁, by rw [hlast]; rfl⟩,
            by rw [wireInterval_gate_last, hlast]⟩
    obtain ⟨g', p', w, hg', hin', hp'_reg, hw'⟩ := hbuild d hd le_rfl
    refine ⟨⟨1, ⟨p', fun _ ↦ w⟩, ⟨hp'_reg, (RegInterval.full_of_pos hd).symm ▸ hw'⟩⟩, rfl,
      by change g' ≤ _; omega, hin'⟩

end SizeLowerBound

end Papers.arxiv_2109_10094
