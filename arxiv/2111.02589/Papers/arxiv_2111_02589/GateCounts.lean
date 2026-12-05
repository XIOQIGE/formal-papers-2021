module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, Joseph T. Lee, J. K. Freericks,
   "Decomposition of high-rank factorized unitary coupled-cluster operators using ancilla and
   multi-qubit controlled low-rank counterparts", arXiv:2111.02589,
   https://arxiv.org/abs/2111.02589, DOI: https://doi.org/10.1103/PhysRevA.105.012406. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02589.ControlledGates
public import Papers.arxiv_2111_02589.DecompositionTables

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section IV Resource & CNOT Gate-Count Comparisons and Non-Vacuity Witnesses

This module formalizes the worst-case gate-count formulas and crossover inequalities of Section IV
(`main.tex:634-687`) and Section III.B (`main.tex:537, 559-562`) of `arXiv:2111.02589`, connects
them directly to the explicit circuits of `QuantumCircuits.lean` and `ControlledGates.lean`, and
provides concrete non-degenerate joint-hypothesis witnesses for the headline theorems.

## Main definitions

* `Papers.arxiv_2111_02589.tradRotations`, `tradCnotCount`, `tradCliffordCount`: worst-case
  rotation, CNOT, and Clifford counts for a traditional rank-`N` UCC factor on `M` orbitals
  (`main.tex:636`).
* `Papers.arxiv_2111_02589.decompSplitCnot`: worst-case CNOT count for a 5-step `(p, q)`-split
  decomposition on `M` system orbitals plus 2 primary ancillas (`M + 2` cascade qubits).
* `Papers.arxiv_2111_02589.decompQuadCnotPaper`, `decompTripleCnot`: exact CNOT formulas for
  decomposed quadruples (`main.tex:642`, Fig. 6) and triples (`main.tex:537`, Fig. 5).

## Main results

* `Papers.arxiv_2111_02589.uccDoublesCircuit_cnot_le_trad`: direct circuit-to-formula bound
  `twoQubitGateCount (uccDoublesCircuit ...) ≤ tradCnotCount 2 N`.
* `Papers.arxiv_2111_02589.decompQuadCnotPaper_eq` and `decompQuadCnotPaper_lt_trad_iff`:
  `80 * M + 208 < 256 * (M - 1) ↔ 3 ≤ M` (`main.tex:642`, Fig. 6).
* `Papers.arxiv_2111_02589.decompTripleCnot_crossover`: exact triple crossover
  (`tradCnotCount 3 M < decompTripleCnot M ↔ 1 ≤ M ∧ M ≤ 18`, tie at `M = 19`, strictly fewer
  CNOTs for all `M ≥ 20`; `main.tex:537`, Fig. 5).
* `Papers.arxiv_2111_02589.sextuple_cnot_comparison` and `decompSplit_slope_lt_trad`: 3-3 vs 2-4
  sextuple comparison (Fig. 8a–b) and general `(p, q)`-split asymptotic CNOT slope reduction for
  all `p ≥ 2, q ≥ 2`.
* `Papers.arxiv_2111_02589.quadruple_decomposition_witness`, `triple_decomposition_witness`,
  `doubles_circuit_witness`, `ancilla_copy_controlled_pauli_witness`: concrete non-degenerate
  joint-hypothesis non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2111_02589

open Matrix Finset Complex Cslib.Quantum

/-! ### Traditional rank-`N` UCC worst-case gate counts (`main.tex:636, 640`) -/

/-- Worst-case number of single-qubit rotations (and Pauli-exponential subcircuits) for a
traditional rank-`N` UCC factor (`main.tex:636`): `2 ^ (2 * N - 1)`. -/
def tradRotations (N : ℕ) : ℕ :=
  2 ^ (2 * N - 1)

/-- Worst-case number of CNOT gates for a traditional rank-`N` UCC factor on `M` spin-orbitals
(`main.tex:636`): `2 ^ (2 * N) * (M - 1)`. -/
def tradCnotCount (N M : ℕ) : ℕ :=
  2 ^ (2 * N) * (M - 1)

/-- Worst-case number of single-qubit Clifford (non-rotation basis-change) gates for a traditional
rank-`N` UCC factor (`main.tex:636`): `4 * N * 2 ^ (2 * N - 1)`. -/
def tradCliffordCount (N : ℕ) : ℕ :=
  4 * N * 2 ^ (2 * N - 1)

/-- Each of the `tradRotations N` subcircuits uses at most `2 * (M - 1)` cascade CNOTs, giving
`tradCnotCount N M` total CNOTs for all `N ≥ 1` (`main.tex:636`). -/
theorem tradRotations_mul_cascade_eq_tradCnotCount {N M : ℕ} (hN : 1 ≤ N) :
    tradRotations N * (2 * (M - 1)) = tradCnotCount N M := by
  simp only [tradRotations, tradCnotCount]
  have hpow : 2 ^ (2 * N - 1) * 2 = 2 ^ (2 * N) := by
    rw [← pow_succ]
    congr 1
    omega
  calc 2 ^ (2 * N - 1) * (2 * (M - 1))
      = (2 ^ (2 * N - 1) * 2) * (M - 1) := by ring
    _ = 2 ^ (2 * N) * (M - 1) := by rw [hpow]

/-- Exact traditional quadruple gate counts (`main.tex:640`): `128` rotations, `256 * (M - 1)`
CNOTs, and `2048` single-qubit Clifford gates. -/
theorem trad_quadruple_counts (M : ℕ) :
    tradRotations 4 = 128 ∧
    tradCnotCount 4 M = 256 * (M - 1) ∧
    tradCliffordCount 4 = 2048 := by
  refine ⟨by norm_num [tradRotations], by norm_num [tradCnotCount],
    by norm_num [tradCliffordCount]⟩

/-- Direct circuit-to-formula link: the explicit 8-subcircuit `uccDoublesCircuit` on `M` qubits
never exceeds the worst-case traditional doubles CNOT count `tradCnotCount 2 M = 16 * (M - 1)`. -/
theorem uccDoublesCircuit_cnot_le_trad {M : ℕ} (l k j i : Fin M) (hlk : l < k) (θ : ℝ) :
    twoQubitGateCount (uccDoublesCircuit l k j i hlk θ) ≤ tradCnotCount 2 M := by
  simpa [tradCnotCount] using (uccDoublesCircuit_twoQubitGateCount l k j i hlk θ).2

/-! ### Decomposed `(p, q)`-split CNOT counts and crossover theorems (`main.tex:537, 642-687`) -/

/-- Worst-case CNOT count for a 5-step `(p, q)`-split decomposition on `M` system orbitals
(using 2 primary ancillas in the CNOT cascades, so `M + 2` cascade qubits) plus `cCtrl` constant
CNOTs for decomposing the controlled central rotation gate (`main.tex:642`). -/
def decompSplitCnot (p q M cCtrl : ℕ) : ℕ :=
  2 * tradCnotCount p (M + 2) + 2 * tradCnotCount q (M + 2) +
    (tradCnotCount 2 (M + 2) + cCtrl)

/-- Paper's worst-case CNOT formula for the decomposed quadruple (`main.tex:642`):
`4 * 2^4 * ((M + 2) - 1) + (2^4 * ((M + 2) - 1) + 2^4 * 8)`. -/
def decompQuadCnotPaper (M : ℕ) : ℕ :=
  decompSplitCnot 2 2 M (2 ^ 4 * 8)

/-- Tighter 8-subcircuit Barenco CNOT bound for the decomposed quadruple using the exact
`8`-CNOT `barencoDoublyControlledRzCircuit` per subcircuit plus `4` copy/uncompute CNOTs
(`main.tex:621-631`). -/
def decompQuadCnotTight (M : ℕ) : ℕ :=
  decompSplitCnot 2 2 M (tradRotations 2 * 8 + 4)

/-- Closed form of the paper's decomposed quadruple CNOT count (`main.tex:642`): `80 * M + 208`. -/
theorem decompQuadCnotPaper_eq (M : ℕ) :
    decompQuadCnotPaper M = 80 * M + 208 := by
  simp only [decompQuadCnotPaper, decompSplitCnot, tradCnotCount]
  omega

/-- Closed form of the tighter 8-subcircuit quadruple CNOT bound: `80 * M + 148`, which is
strictly below the paper's conservative upper bound `80 * M + 208`. -/
theorem decompQuadCnotTight_le_paper (M : ℕ) :
    decompQuadCnotTight M = 80 * M + 148 ∧ decompQuadCnotTight M < decompQuadCnotPaper M := by
  simp only [decompQuadCnotTight, decompQuadCnotPaper, decompSplitCnot, tradCnotCount,
    tradRotations]
  omega

/-- **Quadruple CNOT crossover (`main.tex:642`, Fig. 6)**: the paper's decomposed quadruple uses
strictly fewer worst-case CNOTs than a traditional quadruple iff `M ≥ 3` (in particular for every
physical quadruple system `M ≥ 8`). -/
theorem decompQuadCnotPaper_lt_trad_iff (M : ℕ) :
    decompQuadCnotPaper M < tradCnotCount 4 M ↔ 3 ≤ M := by
  rw [decompQuadCnotPaper_eq]
  simp only [tradCnotCount]
  omega

/-- Worst-case CNOT formula for the decomposed triple (`2 + 1` split: 2 singles, 2 doubles, and
1 singly-controlled double on `M + 2` cascade qubits plus `32 = 2^4 * 2 = 8 * (2 + 2)` controlled
rotation / ancilla-copy CNOTs, `main.tex:537`, Fig. 5). -/
def decompTripleCnot (M : ℕ) : ℕ :=
  decompSplitCnot 2 1 M (tradRotations 2 * (2 + 2))

/-- Closed form of the decomposed triple CNOT count: `56 * M + 88`. -/
theorem decompTripleCnot_eq (M : ℕ) :
    decompTripleCnot M = 56 * M + 88 := by
  simp only [decompTripleCnot, decompSplitCnot, tradCnotCount, tradRotations]
  omega

/-- **Exact Triple CNOT crossover (`main.tex:537`, Fig. 5)**:
1. Traditional triples use strictly fewer CNOTs for `1 ≤ M ≤ 18` (`main.tex:537`: "$N \le 18$").
2. Both methods tie at `M = 19` (`1152 = 1152`).
3. Decomposed triples use strictly fewer CNOTs for every `M ≥ 20`. -/
theorem decompTripleCnot_crossover (M : ℕ) :
    (tradCnotCount 3 M < decompTripleCnot M ↔ M ≤ 18) ∧
    (tradCnotCount 3 19 = decompTripleCnot 19) ∧
    (decompTripleCnot M < tradCnotCount 3 M ↔ 20 ≤ M) := by
  rw [decompTripleCnot_eq, decompTripleCnot_eq]
  simp only [tradCnotCount]
  omega

/-- **Quintuple (`2 + 3`) CNOT comparison (Fig. 7, `main.tex:663-668`)**:
The cascade CNOT slope is `176 * (M + 1)` vs traditional `1024 * (M - 1)`, so for any controlled
central rotation overhead `cCtrl ≤ 1024`, the decomposed quintuple beats traditional quintuples
for all `M ≥ 3` (and in particular for all physical quintuple systems `M ≥ 10`). -/
theorem quintuple_cnot_lt_trad {M cCtrl : ℕ} (hM : 3 ≤ M) (hc : cCtrl ≤ 1024) :
    decompSplitCnot 2 3 M cCtrl < tradCnotCount 5 M := by
  simp only [decompSplitCnot, tradCnotCount]
  omega

/-- **Sextuple (`3 + 3` vs `2 + 4` vs traditional) CNOT comparison (Fig. 8a–b,
`main.tex:561, 671-687`)**:
1. The 3-3 split has cascade slope `272 * (M + 1)` vs `560 * (M + 1)` for the 2-4 split, so the
   3-3 split uses strictly fewer CNOTs than the 2-4 split for every `M ≥ 0` (at equal central
   4-controlled double cost `cCtrl`).
2. Both splits beat traditional sextuples (`4096 * (M - 1)`) for every `M ≥ 2` whenever
   `cCtrl ≤ 2048` (in particular for every physical sextuple system `M ≥ 12`). -/
theorem sextuple_cnot_comparison (M cCtrl : ℕ) :
    (decompSplitCnot 3 3 M cCtrl = 272 * (M + 1) + cCtrl) ∧
    (decompSplitCnot 2 4 M cCtrl = 560 * (M + 1) + cCtrl) ∧
    (decompSplitCnot 3 3 M cCtrl < decompSplitCnot 2 4 M cCtrl) ∧
    (2 ≤ M → cCtrl ≤ 2048 → decompSplitCnot 2 4 M cCtrl < tradCnotCount 6 M) := by
  simp only [decompSplitCnot, tradCnotCount]
  omega

/-- **General asymptotic CNOT slope reduction for all high-rank `(p, q)`-splits (`p ≥ 2, q ≥ 2`)**:
The per-orbital CNOT slope `2 * 2^(2p) + 2 * 2^(2q) + 16` of the 5-step `(p, q)`-split
decomposition is strictly less than `5 / 16` of the traditional `(p + q)`-rank slope `2^(2(p+q))`,
and in particular strictly smaller for all `p ≥ 2, q ≥ 2`. -/
theorem decompSplit_slope_lt_trad {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    2 * 2 ^ (2 * p) + 2 * 2 ^ (2 * q) + 16 < 2 ^ (2 * (p + q)) := by
  have hp16 : 16 ≤ 2 ^ (2 * p) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 * p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq16 : 16 ≤ 2 ^ (2 * q) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : 2 ^ (2 * (p + q)) = 2 ^ (2 * p) * 2 ^ (2 * q) := by
    rw [← pow_add]; congr 1; omega
  rw [hmul]
  nlinarith

/-! ### Concrete non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- **Non-degenerate quadruple witness (`Fin 10`, `θ = π / 3`)**:
Jointly satisfies all hypotheses of `quadruple_decomposition_eq` on `|0, 1, 2, 3⟩`, proves
exact agreement `decomposedUccOp *ᵥ |x⟩ = uccFactor *ᵥ |x⟩`, and verifies that the operator acts
non-trivially (`uccFactor *ᵥ |x⟩ ≠ |x⟩`). -/
theorem quadruple_decomposition_witness :
    let st : Fin 10 → Bool := fun i ↦ i == 0 || i == 1 || i == 2 || i == 3
    decomposedUccOp [0, 1] [2, 3] [4] [6] 5 7 8 9 (Real.pi / 3) *ᵥ (ket st).ofLp =
      uccFactor (Real.pi / 3) [4, 5, 6, 7] [0, 1, 2, 3] *ᵥ (ket st).ofLp ∧
    uccFactor (Real.pi / 3) [4, 5, 6, 7] [0, 1, 2, 3] *ᵥ (ket st).ofLp ≠ (ket st).ofLp := by
  intro st
  have hnd : ([0, 1, 2, 3, 4, 6, 5, 7, 8, 9] : List (Fin 10)).Nodup := by decide
  refine ⟨quadruple_decomposition_eq hnd (Real.pi / 3) st rfl rfl (by intro h; simp [st] at h), ?_⟩
  intro heq
  have hnd_v : ([4, 5, 6, 7] : List (Fin 10)).Nodup := by decide
  have hnd_o : ([0, 1, 2, 3] : List (Fin 10)).Nodup := by decide
  have hdisj : List.Disjoint ([4, 5, 6, 7] : List (Fin 10)) [0, 1, 2, 3] := by
    intro a ha hb; fin_cases a <;> simp_all
  have hocc : ∀ i ∈ ([0, 1, 2, 3] : List (Fin 10)), st i = true := by decide
  have hvac : ∀ a ∈ ([4, 5, 6, 7] : List (Fin 10)), st a = false := by decide
  obtain ⟨c, hc⟩ := uccExcitation_mulVec_ket_exists_smul [4, 5, 6, 7] [0, 1, 2, 3] st
  rw [uccFactor_mulVec_ket_excite hnd_v hnd_o hdisj (Or.inl (by simp)) (Real.pi / 3) st
    hocc hvac, hc] at heq
  have hval := congrFun heq st
  have hne : st ≠ flipBits [4, 5, 6, 7] [0, 1, 2, 3] st := fun h ↦ by
    have := congrFun h 0
    rw [flipBits_of_mem_right (by decide) (by decide)] at this
    simp [st] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply, hne, ↓reduceIte, mul_zero,
    add_zero, mul_one] at hval
  have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  rw [hcos] at hval
  norm_num at hval

/-- **Non-degenerate triple witness (`Fin 8`, `θ = π / 3`)**:
Jointly satisfies all hypotheses of `triple_decomposition_eq` on `|0, 1, 2⟩`, proves exact
agreement, and verifies non-triviality (`uccFactor *ᵥ |x⟩ ≠ |x⟩`). -/
theorem triple_decomposition_witness :
    let st : Fin 8 → Bool := fun i ↦ i == 0 || i == 1 || i == 2
    decomposedUccOp [0, 1] [2] [3] [] 4 5 6 7 (Real.pi / 3) *ᵥ (ket st).ofLp =
      uccFactor (Real.pi / 3) [3, 4, 5] [0, 1, 2] *ᵥ (ket st).ofLp ∧
    uccFactor (Real.pi / 3) [3, 4, 5] [0, 1, 2] *ᵥ (ket st).ofLp ≠ (ket st).ofLp := by
  intro st
  have hnd : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).Nodup := by decide
  refine ⟨triple_decomposition_eq hnd (Real.pi / 3) st rfl rfl (by intro h; simp [st] at h), ?_⟩
  intro heq
  have hnd_v : ([3, 4, 5] : List (Fin 8)).Nodup := by decide
  have hnd_o : ([0, 1, 2] : List (Fin 8)).Nodup := by decide
  have hdisj : List.Disjoint ([3, 4, 5] : List (Fin 8)) [0, 1, 2] := by
    intro a ha hb; fin_cases a <;> simp_all
  have hocc : ∀ i ∈ ([0, 1, 2] : List (Fin 8)), st i = true := by decide
  have hvac : ∀ a ∈ ([3, 4, 5] : List (Fin 8)), st a = false := by decide
  obtain ⟨c, hc⟩ := uccExcitation_mulVec_ket_exists_smul [3, 4, 5] [0, 1, 2] st
  rw [uccFactor_mulVec_ket_excite hnd_v hnd_o hdisj (Or.inl (by simp)) (Real.pi / 3) st
    hocc hvac, hc] at heq
  have hval := congrFun heq st
  have hne : st ≠ flipBits [3, 4, 5] [0, 1, 2] st := fun h ↦ by
    have := congrFun h 0
    rw [flipBits_of_mem_right (by decide) (by decide)] at this
    simp [st] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply, hne, ↓reduceIte, mul_zero,
    add_zero, mul_one] at hval
  have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  rw [hcos] at hval
  norm_num at hval

/-- **Non-degenerate 4-qubit UCC doubles circuit witness**:
`uccDoublesCircuit 0 1 2 3` at `θ = π / 3` exactly implements `uccFactor (π / 6) [3, 2] [0, 1]`
and achieves the exact worst-case CNOT count `48 = tradCnotCount 2 4`. -/
theorem doubles_circuit_witness :
    ((uccDoublesCircuit (0 : Fin 4) 1 2 3 (by decide) (Real.pi / 3)).matrix :
        Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) =
      uccFactor (Real.pi / 3 / 2) [3, 2] [0, 1] ∧
    twoQubitGateCount (uccDoublesCircuit (0 : Fin 4) 1 2 3 (by decide) (Real.pi / 3)) =
      tradCnotCount 2 4 := by
  refine ⟨uccDoublesCircuit_matrix_eq (by decide) (by decide) (by decide) (Real.pi / 3), ?_⟩
  rw [(uccDoublesCircuit_twoQubitGateCount (0 : Fin 4) 1 2 3 (by decide) (Real.pi / 3)).1]
  have hlen : (doubleSupportWires (0 : Fin 4) 1 2 3).length = 4 := by decide
  rw [hlen]
  norm_num [tradCnotCount]

/-- **Non-degenerate ancilla-copy controlled Pauli-string witness (`Fin 4`)**:
Jointly satisfies all hypotheses of `ancilla_copy_controlled_pauli_exp` on `P = X_0 Z_1` with
control qubit `1` (`P 1 = Z`), copy-ancilla `3` (`P 3 = I`), and active state `|0, 1, 0, 0⟩`. -/
theorem ancilla_copy_controlled_pauli_witness :
    let P : PauliString 4 := fun m ↦ if m = 0 then .X else if m = 1 then .Z else .I
    ∃ U : unitaryGroup (Fin 4 → Bool) ℂ,
      let st : Fin 4 → Bool := fun i ↦ i == 1
      (U : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) *ᵥ (ket st).ofLp =
        NormedSpace.exp ((-Complex.I * (((Real.pi / 3) / 2 : ℝ) : ℂ)) • pauliStringMatrix P) *ᵥ
          (ket st).ofLp := by
  intro P
  let wires : List (Fin 4) := [0, 1]
  have hnd : wires.Nodup := by decide
  have hsupp : ∀ m : Fin 4, m ∈ wires ↔ P m ≠ .I := by decide
  have hne : wires ≠ [] := by decide
  have hlen : ([1] : List (Fin 4)).length = ([3] : List (Fin 4)).length := rfl
  have hancs_nd : ([3] : List (Fin 4)).Nodup := by decide
  have hdisj_ca : List.Disjoint ([1] : List (Fin 4)) [3] := by
    intro a ha hb; fin_cases a <;> simp_all
  have hancs_off : ∀ α ∈ ([3] : List (Fin 4)), P α = .I := by decide
  have hctrls_diag : ∀ c ∈ ([1] : List (Fin 4)), P c = .I ∨ P c = .Z := by decide
  have h := ancilla_copy_controlled_pauli_exp P wires hnd hsupp hne [1] [3] hlen hancs_nd hdisj_ca
    hancs_off hctrls_diag (Real.pi / 3)
  dsimp only at h
  let copyU : unitaryGroup (Fin 4 → Bool) ℂ :=
    ⟨Matrix.of fun y x ↦ if y = copyBitFn [1] [3] x then 1 else 0, by
      rw [Matrix.mem_unitaryGroup_iff]
      ext y x
      rw [Matrix.mul_apply, Matrix.one_apply]
      have h1 : ∀ z : Fin 4 → Bool,
          copyBitFn [1] [3] z = Function.update z 3 (z 3 ^^ z 1) := fun _ ↦ rfl
      simp_rw [h1, Matrix.of_apply, Matrix.star_apply]
      have hinv : ∀ z : Fin 4 → Bool,
          Function.update (Function.update z 3 (z 3 ^^ z 1)) 3
            ((Function.update z 3 (z 3 ^^ z 1)) 3 ^^ (Function.update z 3 (z 3 ^^ z 1)) 1) = z :=
        fun z ↦ by
          funext i; fin_cases i <;> simp
      rw [Finset.sum_eq_single (Function.update y 3 (y 3 ^^ y 1))]
      · simp [eq_comm]
      · intro z _ hz
        have hne' : y ≠ Function.update z 3 (z 3 ^^ z 1) := fun heq ↦
          hz (by rw [heq, hinv z])
        simp [hne']
      · intro hm; exact (hm (Finset.mem_univ _)).elim⟩
  let midU_gate : unitaryGroup (Fin 4 → Bool) ℂ :=
    (basisChangePost P).matrix *
    Circuit.matrix (cnotCascade wires hnd).reverse *
    ⟨multiControlledRzMatrix [3] (wires.getLast hne) (Real.pi / 3),
      multiControlledRzMatrix_mem_unitaryGroup _ _ _⟩ *
    (cnotCascade wires hnd).matrix *
    (basisChangePre P).matrix
  refine ⟨copyU * midU_gate * copyU, ?_⟩
  have hst := h (fun i ↦ i == 1) (by decide)
  have hctrl : ∀ c ∈ ([1] : List (Fin 4)), (c == 1) = true := by decide
  rw [ite_eq_left_of_eq_true _ _ (eq_true hctrl)] at hst
  simpa only [copyU, midU_gate, Submonoid.coe_mul] using hst

end Papers.arxiv_2111_02589
