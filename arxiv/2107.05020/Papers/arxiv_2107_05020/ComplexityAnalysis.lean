module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjing Cui, Yifeng Xiong, Soon Xin Ng,
   Lajos Hanzo, "Quantum Approximate Optimization Algorithm Based Maximum Likelihood Detection",
   arXiv:2107.05020 (v1), https://arxiv.org/abs/2107.05020. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05020.QAOADetection

/-!
# Complexity Analysis and Classical Simulation Memory Bounds

This module formalizes Section VI of `arXiv:2107.05020v1` under standard
Lean axioms:
1. Exact quantum gate counts for the phase unitary $U(H_f, \gamma)$ (`phaseUnitaryGateCount`,
   linked directly to the commuting $ZZ$ and $Z$ gate lists in `mlPhaseUnitary_eq_comp_zz_and_z`),
   the mixer unitary $U(H_B, \beta)$ (`mixerUnitaryGateCount`, linked to `qaoaMixerUnitary_def`),
   single alternating layers (`qaoaLayerGateCount`), and depth-$p$ circuits including $N$ initial
   Hadamard state-preparation gates (`qaoaTotalGateCount`), together with the exact discrepancy
   $2 N (p - 1)$ against the displayed formula $(N + 5) N p / 2$ for $p \ge 2$.
2. Classical COBYLA optimization complexity: interpolation point count
   $m = (p + 1)(2p + 1) = 2p^2 + 3p + 1$, per-iteration evaluations $O(p^4)$, single-$F_p$
   evaluation arithmetic cost $4p \cdot 8^N + (4p + 1)\cdot 4^N \le (8p + 1)\cdot 8^N$, and total
   $O(I p^5 8^N)$ scaling (`cobylaTotalComplexity_le`).
3. Classical single-precision memory capacity bounds under 16 GiB RAM ($2^{34}$ bytes): dense
   unitary matrices fit iff $N \le 15$ (`unitaryMemoryBytes_le_ram16GiB_iff`), whereas state vectors
   fit iff $N \le 31$ (`stateMemoryBytes_le_ram16GiB_iff`) and strictly under 16 GiB iff
   $N \le 30$ (`stateMemoryBytes_lt_ram16GiB_iff`).

## Main declarations

- `Papers.arxiv_2107_05020.phaseUnitaryGateCount`,
  `Papers.arxiv_2107_05020.length_mlPhaseUnitary_gateLists`,
  `Papers.arxiv_2107_05020.two_mul_phaseUnitaryGateCount`,
  `Papers.arxiv_2107_05020.mixerUnitaryGateCount`,
  `Papers.arxiv_2107_05020.length_qaoaMixerUnitary_list`,
  `Papers.arxiv_2107_05020.qaoaLayerGateCount`,
  `Papers.arxiv_2107_05020.two_mul_qaoaLayerGateCount`,
  `Papers.arxiv_2107_05020.qaoaTotalGateCount`,
  `Papers.arxiv_2107_05020.two_mul_qaoaTotalGateCount_depth_one`,
  `Papers.arxiv_2107_05020.two_mul_qaoaTotalGateCount_add_erratum`,
  `Papers.arxiv_2107_05020.qaoaTotalGateCount_p_ge_two_counterexample`:
  quantum circuit gate counts linked to the constructed unitaries and $p \ge 2$ gate-count disproof.
- `Papers.arxiv_2107_05020.cobylaInterpPoints`,
  `Papers.arxiv_2107_05020.cobylaInterpPoints_eq_poly`,
  `Papers.arxiv_2107_05020.cobylaIterEvals_le`,
  `Papers.arxiv_2107_05020.fpEvalComplexity`,
  `Papers.arxiv_2107_05020.fpEvalComplexity_le`,
  `Papers.arxiv_2107_05020.cobylaTotalComplexity`,
  `Papers.arxiv_2107_05020.cobylaTotalComplexity_le`:
  COBYLA interpolation points and $O(I p^5 8^N)$ classical optimization complexity.
- `Papers.arxiv_2107_05020.stateMemoryBytes`,
  `Papers.arxiv_2107_05020.unitaryMemoryBytes`,
  `Papers.arxiv_2107_05020.ram16GiB`,
  `Papers.arxiv_2107_05020.unitaryMemoryBytes_le_ram16GiB_iff`,
  `Papers.arxiv_2107_05020.stateMemoryBytes_le_ram16GiB_iff`,
  `Papers.arxiv_2107_05020.stateMemoryBytes_lt_ram16GiB_iff`:
  16 GiB RAM qubit capacity limits.

## Source correspondence

- `qaoa_ml.tex`:
  - Section VI (`\label{sec:comanal}`, Eq. (42), lines 614–634).

## Formalization Notes

- **Section VI (line 617)**: The total depth-$p$ QAOA gate count is displayed as $(N + 5) N p / 2$,
  which multiplies the $N$ initial state-preparation Hadamard gates by $p$ instead of counting
  them once ($N + p N(N + 3)/2$). The two expressions agree when $p = 1$
  (`two_mul_qaoaTotalGateCount_depth_one`), whereas for $p \ge 2$ and $N \ge 1$ the displayed
  formula overcounts by $N(p - 1) > 0$ (`two_mul_qaoaTotalGateCount_add_erratum`,
  `qaoaTotalGateCount_p_ge_two_counterexample`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2107_05020

/-! ### Quantum Gate Counts and Gate-Decomposition Correspondence -/

/-- Number of elementary quantum phase gates $\binom{N}{2} + N = N(N+1)/2$ required to implement a
single QAOA problem phase unitary $U(H_f, \gamma)$ on $N$ qubits. -/
def phaseUnitaryGateCount (N : ℕ) : ℕ := N.choose 2 + N

/-- Definitional expansion of `phaseUnitaryGateCount`. -/
lemma phaseUnitaryGateCount_def (N : ℕ) : phaseUnitaryGateCount N = N.choose 2 + N := rfl

/-- Evaluation of `phaseUnitaryGateCount`. -/
@[simp, grind =]
lemma phaseUnitaryGateCount_apply (N : ℕ) : phaseUnitaryGateCount N = N.choose 2 + N := rfl

private lemma sum_card_filter_lt_eq_choose_two (N : ℕ) :
    (∑ k : Fin N, (Finset.univ.filter (fun l : Fin N ↦ k < l)).card) = N.choose 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : Finset.univ.filter (fun l : Fin (N + 1) ↦ Fin.last N < l) = ∅ := by
      ext x; simp [Fin.le_last]
    have hcard : ∀ j : Fin N,
        (Finset.univ.filter (fun l : Fin (N + 1) ↦ j.castSucc < l)).card =
          (Finset.univ.filter (fun l : Fin N ↦ j < l)).card + 1 := fun j ↦ by
      have heq : Finset.univ.filter (fun l : Fin (N + 1) ↦ j.castSucc < l) =
          insert (Fin.last N)
            ((Finset.univ.filter (fun l : Fin N ↦ j < l)).map Fin.castSuccEmb) := by
        ext x
        induction x using Fin.lastCases with
        | last => simp [Fin.castSucc_lt_last]
        | cast y =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.castSuccEmb_apply, Finset.mem_map]
          constructor
          · intro hjy
            right
            exact ⟨y, Fin.castSucc_lt_castSucc_iff.mp hjy, rfl⟩
          · rintro (h | ⟨w, hw, hy⟩)
            · exact absurd h (Fin.castSucc_ne_last y)
            · rw [← hy]
              exact Fin.castSucc_lt_castSucc_iff.mpr hw
      have hnot : Fin.last N ∉
          (Finset.univ.filter (fun l : Fin N ↦ j < l)).map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSuccEmb_apply, not_exists, not_and]
        intro w _ h
        exact absurd h (Fin.castSucc_ne_last w)
      rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_map]
    simp_rw [hcard]
    rw [hlast, Finset.card_empty, add_zero, Finset.sum_add_distrib, ih, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, mul_one, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- The total gate list length in the `mlPhaseUnitary_eq_comp_zz_and_z` factorization equals
`phaseUnitaryGateCount N` ($\binom{N}{2}$ two-qubit $ZZ$ gates plus $N$ single-qubit $Z$ gates). -/
theorem length_mlPhaseUnitary_gateLists (N : ℕ) :
    ((List.finRange N).map (fun k : Fin N ↦
        (List.finRange N).filter (fun l ↦ decide (k < l)))).flatten.length +
      (List.finRange N).length = phaseUnitaryGateCount N := by
  rw [List.length_flatten, List.map_map, List.length_finRange, phaseUnitaryGateCount_def]
  congr 1
  have hsum :
      ((List.finRange N).map (List.length ∘ fun k : Fin N ↦
        (List.finRange N).filter (fun l ↦ decide (k < l)))).sum =
        ∑ k : Fin N, (Finset.univ.filter (fun l : Fin N ↦ k < l)).card := by
    rw [Fin.sum_univ_def]
    rfl
  rw [hsum, sum_card_filter_lt_eq_choose_two]

private lemma two_mul_choose_two (N : ℕ) : 2 * N.choose 2 = N * (N - 1) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases N with
    | zero => rfl
    | succ N => simp only [Nat.add_sub_cancel]; ring

/-- Twice the phase unitary gate count equals $N(N+1)$, confirming
$\binom{N}{2} + N = \frac{N(N+1)}{2}$. -/
theorem two_mul_phaseUnitaryGateCount (N : ℕ) :
    2 * phaseUnitaryGateCount N = N * (N + 1) := by
  rw [phaseUnitaryGateCount_def, mul_add, two_mul_choose_two]
  cases N with
  | zero => rfl
  | succ N => simp only [Nat.add_sub_cancel]; ring

/-- Number of single-qubit Pauli-$X$ rotation gates $N$ required to implement a single QAOA mixer
unitary $U(H_B, \beta)$ on $N$ qubits. -/
def mixerUnitaryGateCount (N : ℕ) : ℕ := N

/-- Definitional expansion of `mixerUnitaryGateCount`. -/
lemma mixerUnitaryGateCount_def (N : ℕ) : mixerUnitaryGateCount N = N := rfl

/-- Evaluation of `mixerUnitaryGateCount`. -/
@[simp, grind =]
lemma mixerUnitaryGateCount_apply (N : ℕ) : mixerUnitaryGateCount N = N := rfl

/-- The number of single-qubit rotations in `qaoaMixerUnitary_def` equals
`mixerUnitaryGateCount N`. -/
theorem length_qaoaMixerUnitary_list (N : ℕ) :
    (List.finRange N).length = mixerUnitaryGateCount N :=
  List.length_finRange

/-- Number of unitary gates $\binom{N}{2} + 2N = N(N+3)/2$ required to implement one alternating
QAOA layer $U(H_B, \beta) U(H_f, \gamma)$ on $N$ qubits. -/
def qaoaLayerGateCount (N : ℕ) : ℕ := phaseUnitaryGateCount N + mixerUnitaryGateCount N

/-- Definitional expansion of `qaoaLayerGateCount`. -/
lemma qaoaLayerGateCount_def (N : ℕ) :
    qaoaLayerGateCount N = phaseUnitaryGateCount N + mixerUnitaryGateCount N := rfl

/-- Evaluation of `qaoaLayerGateCount`. -/
@[simp, grind =]
lemma qaoaLayerGateCount_apply (N : ℕ) :
    qaoaLayerGateCount N = phaseUnitaryGateCount N + mixerUnitaryGateCount N := rfl

/-- Twice the single-layer QAOA gate count equals $N(N+3)$, confirming that implementing
$U(H_f, \gamma)$ and $U(H_B, \beta)$ requires $\frac{N(N+3)}{2}$ gates. -/
theorem two_mul_qaoaLayerGateCount (N : ℕ) :
    2 * qaoaLayerGateCount N = N * (N + 3) := by
  rw [qaoaLayerGateCount_def, mul_add, two_mul_phaseUnitaryGateCount, mixerUnitaryGateCount_def]
  ring

/-- Total quantum gate count $N + p \cdot \frac{N(N+3)}{2}$ for an $N$-qubit depth-$p$ QAOA circuit,
including $N$ initial Hadamard gates to prepare $|\psi(0)\rangle$ and $p$ alternating layers. -/
def qaoaTotalGateCount (N p : ℕ) : ℕ := N + p * qaoaLayerGateCount N

/-- Definitional expansion of `qaoaTotalGateCount`. -/
lemma qaoaTotalGateCount_def (N p : ℕ) :
    qaoaTotalGateCount N p = N + p * qaoaLayerGateCount N := rfl

/-- Evaluation of `qaoaTotalGateCount`. -/
@[simp, grind =]
lemma qaoaTotalGateCount_apply (N p : ℕ) :
    qaoaTotalGateCount N p = N + p * qaoaLayerGateCount N := rfl

/-- At circuit depth $p = 1$, twice the total QAOA gate count (including the $N$ initial Hadamard
gates) equals $N(N+5)$. -/
theorem two_mul_qaoaTotalGateCount_depth_one (N : ℕ) :
    2 * qaoaTotalGateCount N 1 = N * (N + 5) := by
  rw [qaoaTotalGateCount_def, one_mul, mul_add, two_mul_qaoaLayerGateCount]; ring

/-- Exact relation between the true depth-$p$ total gate count `qaoaTotalGateCount N p` and the
displayed Section VI formula $(N + 5) N p / 2$ for $p \ge 1$: the displayed formula overcounts by
$N(p - 1)$. -/
theorem two_mul_qaoaTotalGateCount_add_erratum (N : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    2 * qaoaTotalGateCount N p + 2 * N * (p - 1) = (N + 5) * N * p := by
  rw [qaoaTotalGateCount_def, mul_add]
  have hmul : 2 * (p * qaoaLayerGateCount N) = p * (N * (N + 3)) := by
    calc 2 * (p * qaoaLayerGateCount N) = p * (2 * qaoaLayerGateCount N) := by ring
      _ = p * (N * (N + 3)) := by rw [two_mul_qaoaLayerGateCount]
  rw [hmul]
  zify [hp]
  ring

/-- **Counterexample to the Section VI Depth-$p$ Gate Count Formula for $p \ge 2$**: for $N = 1$
and $p = 2$, the circuit uses $1$ initial Hadamard gate plus $2$ layers of $2$ gates, totaling
$5$ gates, whereas $(N + 5) N p / 2 = 6 \ne 5$. -/
theorem qaoaTotalGateCount_p_ge_two_counterexample :
    qaoaTotalGateCount 1 2 = 5 ∧ qaoaTotalGateCount 1 2 ≠ (1 + 5) * 1 * 2 / 2 := by
  refine ⟨by decide, by decide⟩

/-- For all $N \ge 1$ and $p \ge 2$, the displayed formula $(N + 5) N p / 2$ strictly exceeds
`qaoaTotalGateCount N p`. -/
theorem qaoaTotalGateCount_lt_displayed (N p : ℕ) (hN : 1 ≤ N) (hp : 2 ≤ p) :
    qaoaTotalGateCount N p < (N + 5) * N * p / 2 := by
  have hp1 : 1 ≤ p := by omega
  have heq := two_mul_qaoaTotalGateCount_add_erratum N hp1
  have hge2 : 2 ≤ 2 * N * (p - 1) := by
    have hp' : 1 ≤ p - 1 := by omega
    nlinarith
  omega

/-! ### Classical COBYLA Optimization Complexity -/

/-- Number of linear-approximation interpolation points
$m = (p + 1)(2p + 1) = \frac{1}{2}(2p + 1)(2p + 2) = 2p^2 + 3p + 1$ used by the classical COBYLA
optimizer when optimizing the $2p$ variational parameters
$(\boldsymbol{\gamma}, \boldsymbol{\beta})$ of a depth-$p$ QAOA circuit. -/
def cobylaInterpPoints (p : ℕ) : ℕ := (p + 1) * (2 * p + 1)

/-- Definitional expansion of `cobylaInterpPoints`. -/
lemma cobylaInterpPoints_def (p : ℕ) : cobylaInterpPoints p = (p + 1) * (2 * p + 1) := rfl

/-- Evaluation of `cobylaInterpPoints`. -/
@[simp, grind =]
lemma cobylaInterpPoints_apply (p : ℕ) : cobylaInterpPoints p = (p + 1) * (2 * p + 1) := rfl

/-- Polynomial expansion $m = 2p^2 + 3p + 1$ for the number of COBYLA interpolation points. -/
theorem cobylaInterpPoints_eq_poly (p : ℕ) :
    cobylaInterpPoints p = 2 * p ^ 2 + 3 * p + 1 := by
  rw [cobylaInterpPoints_def]; ring

/-- Twice the number of COBYLA interpolation points equals $(2p + 1)(2p + 2)$. -/
theorem two_mul_cobylaInterpPoints (p : ℕ) :
    2 * cobylaInterpPoints p = (2 * p + 1) * (2 * p + 2) := by
  rw [cobylaInterpPoints_def]; ring

/-- Quadratic per-iteration COBYLA function-evaluation count $m^2$ as a function of depth $p$. -/
def cobylaIterEvals (p : ℕ) : ℕ := cobylaInterpPoints p ^ 2

/-- Definitional expansion of `cobylaIterEvals`. -/
lemma cobylaIterEvals_def (p : ℕ) : cobylaIterEvals p = cobylaInterpPoints p ^ 2 := rfl

/-- Evaluation of `cobylaIterEvals`. -/
@[simp, grind =]
lemma cobylaIterEvals_apply (p : ℕ) : cobylaIterEvals p = cobylaInterpPoints p ^ 2 := rfl

/-- Explicit $O(p^4)$ upper bound on the number of COBYLA function evaluations per iteration for
$p \ge 1$: $m^2 \le 36 p^4$. -/
theorem cobylaIterEvals_le {p : ℕ} (hp : 1 ≤ p) :
    cobylaIterEvals p ≤ 36 * p ^ 4 := by
  rw [cobylaIterEvals_def, cobylaInterpPoints_eq_poly]
  have hm : 2 * p ^ 2 + 3 * p + 1 ≤ 6 * p ^ 2 := by nlinarith
  calc (2 * p ^ 2 + 3 * p + 1) ^ 2 ≤ (6 * p ^ 2) ^ 2 := Nat.pow_le_pow_left hm 2
    _ = 36 * p ^ 4 := by ring

/-- Worst-case classical arithmetic operation count $4p \cdot 8^N + (4p + 1) \cdot 4^N$ for a
single evaluation of $F_p$ via $4p$ dense $2^N \times 2^N$ matrix exponentials ($O(8^N)$ each)
and $4p + 1$ matrix dot products ($O(4^N)$ each). -/
def fpEvalComplexity (N p : ℕ) : ℕ := 4 * p * 8 ^ N + (4 * p + 1) * 4 ^ N

/-- Definitional expansion of `fpEvalComplexity`. -/
lemma fpEvalComplexity_def (N p : ℕ) :
    fpEvalComplexity N p = 4 * p * 8 ^ N + (4 * p + 1) * 4 ^ N := rfl

/-- Evaluation of `fpEvalComplexity`. -/
@[simp, grind =]
lemma fpEvalComplexity_apply (N p : ℕ) :
    fpEvalComplexity N p = 4 * p * 8 ^ N + (4 * p + 1) * 4 ^ N := rfl

/-- Dominance of the $8^N$ matrix-exponential term in classical $F_p$ evaluation:
$4p \cdot 8^N + (4p + 1) \cdot 4^N \le (8p + 1) \cdot 8^N$. -/
theorem fpEvalComplexity_le (N p : ℕ) :
    fpEvalComplexity N p ≤ (8 * p + 1) * 8 ^ N := by
  rw [fpEvalComplexity_def]
  have hpow : 4 ^ N ≤ 8 ^ N := Nat.pow_le_pow_left (by decide) N
  have hmul : (4 * p + 1) * 4 ^ N ≤ (4 * p + 1) * 8 ^ N := Nat.mul_le_mul_left (4 * p + 1) hpow
  linarith

/-- Total classical COBYLA optimization operation count over $I$ iterations at depth $p$ on $N$
qubits: $I \cdot m^2 \cdot (4p \cdot 8^N + (4p + 1) \cdot 4^N)$. -/
def cobylaTotalComplexity (I N p : ℕ) : ℕ := I * cobylaIterEvals p * fpEvalComplexity N p

/-- Definitional expansion of `cobylaTotalComplexity`. -/
lemma cobylaTotalComplexity_def (I N p : ℕ) :
    cobylaTotalComplexity I N p = I * cobylaIterEvals p * fpEvalComplexity N p := rfl

/-- Explicit $O(I p^5 8^N)$ upper bound on the classical COBYLA solver complexity for $p \ge 1$. -/
theorem cobylaTotalComplexity_le (I N : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    cobylaTotalComplexity I N p ≤ 324 * I * p ^ 5 * 8 ^ N := by
  rw [cobylaTotalComplexity_def]
  have h1 : cobylaIterEvals p ≤ 36 * p ^ 4 := cobylaIterEvals_le hp
  have h2 : fpEvalComplexity N p ≤ 9 * p * 8 ^ N :=
    (fpEvalComplexity_le N p).trans (Nat.mul_le_mul_right (8 ^ N) (by omega))
  calc I * cobylaIterEvals p * fpEvalComplexity N p
      ≤ I * (36 * p ^ 4) * (9 * p * 8 ^ N) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left I h1) h2
    _ = 324 * I * p ^ 5 * 8 ^ N := by ring

/-- Even at depth $p = 1$ with $I \ge 1$ iterations, `cobylaTotalComplexity` grows at least as
fast as $8^N$. -/
theorem pow_eight_le_cobylaTotalComplexity_depth_one {I : ℕ} (hI : 1 ≤ I) (N : ℕ) :
    8 ^ N ≤ cobylaTotalComplexity I N 1 := by
  rw [cobylaTotalComplexity_def, cobylaIterEvals_def, cobylaInterpPoints_def, fpEvalComplexity_def]
  have hm : 1 ≤ ((1 + 1) * (2 * 1 + 1)) ^ 2 := by decide
  have heval : 8 ^ N ≤ 4 * 1 * 8 ^ N + (4 * 1 + 1) * 4 ^ N :=
    calc 8 ^ N = 1 * 8 ^ N := (one_mul _).symm
      _ ≤ 4 * 1 * 8 ^ N := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 4 * 1 * 8 ^ N + (4 * 1 + 1) * 4 ^ N := Nat.le_add_right _ _
  calc 8 ^ N ≤ 1 * 1 * 8 ^ N := by simp
    _ ≤ I * ((1 + 1) * (2 * 1 + 1)) ^ 2 * (4 * 1 * 8 ^ N + (4 * 1 + 1) * 4 ^ N) :=
      Nat.mul_le_mul (Nat.mul_le_mul hI hm) heval

/-! ### Classical Simulation Memory Requirements under 16 GiB RAM -/

/-- Memory in bytes $2^{N+3} = 8 \cdot 2^N$ required to store an $N$-qubit state vector in
single-precision complex format ($2^N$ complex amplitudes $= 2^{N+1}$ four-byte floats). -/
def stateMemoryBytes (N : ℕ) : ℕ := 2 ^ (N + 3)

/-- Definitional expansion of `stateMemoryBytes`. -/
lemma stateMemoryBytes_def (N : ℕ) : stateMemoryBytes N = 2 ^ (N + 3) := rfl

/-- Evaluation of `stateMemoryBytes`. -/
@[simp, grind =]
lemma stateMemoryBytes_apply (N : ℕ) : stateMemoryBytes N = 2 ^ (N + 3) := rfl

/-- Memory in bytes $2^{2N+3} = 8 \cdot 2^{2N}$ required to store a dense $2^N \times 2^N$ unitary
operator matrix in single-precision complex format ($2^{2N}$ complex entries). -/
def unitaryMemoryBytes (N : ℕ) : ℕ := 2 ^ (2 * N + 3)

/-- Definitional expansion of `unitaryMemoryBytes`. -/
lemma unitaryMemoryBytes_def (N : ℕ) : unitaryMemoryBytes N = 2 ^ (2 * N + 3) := rfl

/-- Evaluation of `unitaryMemoryBytes`. -/
@[simp, grind =]
lemma unitaryMemoryBytes_apply (N : ℕ) : unitaryMemoryBytes N = 2 ^ (2 * N + 3) := rfl

/-- 16 GiB of classical RAM expressed in bytes: $16 \times 2^{30} = 2^{34}$ bytes. -/
def ram16GiB : ℕ := 16 * 2 ^ 30

/-- Definitional expansion of `ram16GiB`. -/
lemma ram16GiB_def : ram16GiB = 16 * 2 ^ 30 := rfl

/-- Exact power-of-two representation of 16 GiB RAM: $16 \times 2^{30} = 2^{34}$ bytes. -/
theorem ram16GiB_eq : ram16GiB = 2 ^ 34 := rfl

/-- **Unitary-Matrix 16 GiB RAM Qubit Capacity Bound**: a dense $N$-qubit unitary matrix of size
$2^{2N+3}$ bytes fits within 16 GiB ($2^{34}$ bytes) of RAM if and only if $N \le 15$. -/
theorem unitaryMemoryBytes_le_ram16GiB_iff (N : ℕ) :
    unitaryMemoryBytes N ≤ ram16GiB ↔ N ≤ 15 := by
  rw [unitaryMemoryBytes_def, ram16GiB_eq, Nat.pow_le_pow_iff_right (by decide : 1 < 2)]; omega

/-- A 30-qubit state vector ($2^{33} = 8$ GiB) fits strictly within 16 GiB ($2^{34}$ bytes) of
RAM. -/
theorem stateMemoryBytes_thirty_lt_ram16GiB :
    stateMemoryBytes 30 < ram16GiB := by decide

/-- **State-Vector 16 GiB RAM Qubit Capacity Bound (Non-Strict)**: an $N$-qubit state vector of
size $2^{N+3}$ bytes satisfies $2^{N+3} \le 2^{34}$ if and only if $N \le 31$. -/
theorem stateMemoryBytes_le_ram16GiB_iff (N : ℕ) :
    stateMemoryBytes N ≤ ram16GiB ↔ N ≤ 31 := by
  rw [stateMemoryBytes_def, ram16GiB_eq, Nat.pow_le_pow_iff_right (by decide : 1 < 2)]; omega

/-- **State-Vector 16 GiB RAM Qubit Capacity Bound (Strict)**: leaving runtime overhead below 16 GiB
($2^{N+3} < 2^{34}$), the maximum simulated qubit count is $N = 30$. -/
theorem stateMemoryBytes_lt_ram16GiB_iff (N : ℕ) :
    stateMemoryBytes N < ram16GiB ↔ N ≤ 30 := by
  rw [stateMemoryBytes_def, ram16GiB_eq, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)]; omega

end Papers.arxiv_2107_05020
