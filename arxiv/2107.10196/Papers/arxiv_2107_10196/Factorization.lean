module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raja Selvarajan, Vivek Dixit, Xingshan Cui,
   Travis S. Humble, Sabre Kais, "Prime Factorization Using Quantum Variational Imaginary Time
   Evolution", arXiv:2107.10196, https://arxiv.org/abs/2107.10196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2107_10196.Defs
public import Papers.arxiv_2107_10196.QiteDynamics
public import Papers.arxiv_2107_10196.VariationalQfi

import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime Factorization Hamiltonian, `N = 15` Example, and Per-Iteration Complexity

Formalizes Section 3 (`main.tex:112–136`), Section 4 (`main.tex:139–183`), Appendix B
(`main.tex:406–414`), and the headline `O(n⁵ d)` per-iteration circuit complexity claim
(`main.tex:52, 65, 135, 413`) of *Prime Factorization Using Quantum Variational Imaginary Time
Evolution* (`arXiv:2107.10196`).

## Main definitions

- `factorCost`, `binVal`, `oddBinVal`, `spinToBit`, `bitToSpin`, `spinOp`, `bitProj`,
  `oddFactorOp`, `factorHamiltonian`: binary/spin encoding and Pauli-`Z` prime-factorization
  Hamiltonian (Section 3 Eqs. (8)–(9), `main.tex:118–129, 170`).
- `h15Cost`, `h15Binary`, `h15SpinLiteral`, `h15SpinRepaired`, `sol15`, `h15QuantumSpinPoly`:
  worked `N = 15 = 5 × 3` Hamiltonian polynomials and solution ket (Section 4).
- `pairLT`, `hamiltonianTermCount`, `spinBasisTermCount`, `circuitsForC`, `circuitsForM`,
  `circuitsPerIteration`, `circuitsPerIterationSpin`: Appendix B term and circuit counts.

## Main results

- `factorCost_nonneg`, `factorCost_eq_zero_iff`, `odd_biprime_factor_bounds`: cost function
  `H(p, q) = (N - p q)²` and odd-factor bit-length reduction excluding trivial factorizations
  `(N, 1)` and `(1, N)` (Section 3, `main.tex:118–129`).
- `factorHamiltonian_eq_diagonal`, `factorHamiltonian_isHermitian`,
  `factorHamiltonian_posSemidef`, `qite_factorHamiltonian_tendsto_solutions`: diagonal spectrum of
  the Pauli-spin factoring Hamiltonian and large-`τ` QITE convergence to exact factorizations
  (Section 3 Eq. (10), `main.tex:129–134`).
- `h15_binary_expansion`, `h15_spin_literal_counterexample`, `h15_spin_repaired_eq`,
  `h15_quantumSpinPoly_eq_factorHamiltonian`, `h15_unique_ground_state`,
  `h15_qite_prob_at_one_gt_ninety_percent`, `h15_qite_tendsto_ket_sol15`: worked `N = 15 = 5 × 3`
  example including counterexample and sharp repair for the subscript typo in Eq. (12)
  (`main.tex:166`) and the `> 90%` ground-state probability bound at `T = 1` (`main.tex:171–174`).
- `binary_factor_cost_expansion`, `hamiltonianTermCount_eq_five_families`,
  `hamiltonianTermCount_isBigO`, `circuitsForC_isBigO`, `circuitsForM_isBigO`,
  `circuitsPerIteration_isBigO`, `circuitsPerIterationSpin_isBigO`: exact `[n(n+1)/2]² + 1`
  five-family monomial count and `O(n⁵ d)` per-iteration circuit complexity when `d = O(n³)`
  (Appendix B, `main.tex:406–414`).
- `nonvacuity_qite_and_variational_qfi_for_15`: unconditional non-degenerate joint witness on the
  3-qubit `N = 15` instance.
-/

public section

namespace Papers.arxiv_2107_10196

open scoped InnerProductSpace Matrix ComplexOrder Asymptotics
open Cslib Cslib.Quantum Cslib.BitString Filter Topology

section PrimeFactorizationEncoding

/-- Prime-factorization optimization cost `H(p, q) = (N - p q)²` (Section 3 Eq. (8),
`main.tex:118`). -/
@[expose] def factorCost (N p q : ℕ) : ℝ :=
  ((N : ℝ) - (p : ℝ) * (q : ℝ)) ^ 2

/-- Unsigned integer value of a `k`-bit string `b` via `Cslib.BitString.equivFin`
(Section 3 Eq. (9), `main.tex:123–126`). -/
@[expose] def binVal {k : ℕ} (b : Cslib.BitString k) : ℕ :=
  (Cslib.BitString.equivFin k b : ℕ)

/-- Odd integer encoded by `k` free bits with least-significant bit fixed to `1`:
`1 + 2 * binVal b` (Section 3, `main.tex:129`). -/
@[expose] def oddBinVal {k : ℕ} (b : Cslib.BitString k) : ℕ :=
  1 + 2 * binVal b

/-- Affine spin-to-binary transformation `b_i = (s_i + 1) / 2` mapping `-1 ↦ 0` and `+1 ↦ 1`
(Section 3, `main.tex:129`). -/
@[expose] noncomputable def spinToBit (s : ℝ) : ℝ :=
  (s + 1) / 2

/-- Binary-to-spin encoding mapping `false ↦ -1` and `true ↦ +1` (`-Cslib.BitString.signVal b`,
Section 3, `main.tex:129`). -/
@[expose] def bitToSpin (b : Bool) : ℝ :=
  -signVal b

/-- Single-qubit spin operator `S_i = -Z_i` built from `Cslib.Quantum.pauliZPow`, with eigenvalue
`+1` on `|1⟩` (`true`) and `-1` on `|0⟩` (`false`) so `(I + S_i)/2` projects onto `b_i = 1`
(Sections 3 & 4, `main.tex:129, 170`). -/
@[expose] noncomputable def spinOp {k : ℕ} (i : Fin k) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  -(pauliZPow (Pi.single i true))

/-- Binary-variable operator `(I + S_i) / 2` projecting onto computational basis states with
bit `i = true` (Section 3, `main.tex:129`). -/
@[expose] noncomputable def bitProj {k : ℕ} (i : Fin k) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  ((1 / 2 : ℂ)) • ((1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) + spinOp i)

/-- Diagonal quantum operator encoding an odd factor `1 + ∑_{i < m} 2^(i+1) b_{vars i}` on
`k` qubits (Section 3, `main.tex:123–129`). -/
@[expose] noncomputable def oddFactorOp {k m : ℕ} (vars : Fin m ↪ Fin k) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) +
    ∑ i : Fin m, ((2 ^ (i.val + 1) : ℕ) : ℂ) • bitProj (vars i)

/-- Quantum factoring Hamiltonian `H = (N I - P Q)²` on `m + l` qubits constructed directly from
the Pauli spin operators `spinOp` via `b_i = (I + S_i)/2` (Section 3, Eqs. (8)–(9),
`main.tex:118–129, 170`). -/
@[expose] noncomputable def factorHamiltonian (N m l : ℕ) :
    Matrix (Fin (m + l) → Bool) (Fin (m + l) → Bool) ℂ :=
  let pOp : Matrix (Fin (m + l) → Bool) (Fin (m + l) → Bool) ℂ :=
    oddFactorOp (Fin.castAddEmb l)
  let qOp : Matrix (Fin (m + l) → Bool) (Fin (m + l) → Bool) ℂ :=
    oddFactorOp (Fin.natAddEmb m)
  ((N : ℂ) • (1 : Matrix (Fin (m + l) → Bool) (Fin (m + l) → Bool) ℂ) - pOp * qOp) ^ 2

/-- The factorization cost `H(p, q) = (N - p q)²` is always nonnegative (Section 3 Eq. (8),
`main.tex:118–121`). -/
theorem factorCost_nonneg (N p q : ℕ) : 0 ≤ factorCost N p q :=
  sq_nonneg _

/-- Global minima of `H(p, q) = (N - p q)²` have value `0` and characterize exact factorizations
`p * q = N` (Section 3, `main.tex:121`). -/
theorem factorCost_eq_zero_iff (N p q : ℕ) : factorCost N p q = 0 ↔ p * q = N := by
  rw [factorCost, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h
    have hnat : (N : ℝ) = ((p * q : ℕ) : ℝ) := by simpa [Nat.cast_mul] using h
    exact (Nat.cast_inj.mp hnat).symm
  · intro h
    rw [← h, Nat.cast_mul]

/-- Binary value of a `k`-bit string is strictly less than `2 ^ k`. -/
theorem binVal_lt {k : ℕ} (b : Cslib.BitString k) : binVal b < 2 ^ k :=
  (Cslib.BitString.equivFin k b).isLt

/-- Weighted-sum expansion `binVal b = ∑_{i < k} b_i 2^i` (Section 3 Eq. (9),
`main.tex:123–126`). -/
theorem binVal_eq_sum {k : ℕ} (b : Cslib.BitString k) :
    binVal b = ∑ i : Fin k, (b i).toNat * 2 ^ (i : ℕ) :=
  Cslib.BitString.val_equivFin_eq_sum b

/-- `oddBinVal b = 1 + 2 * binVal b` is always odd and strictly less than `2 ^ (k + 1)`
(Section 3, `main.tex:129`). -/
theorem oddBinVal_odd_and_lt {k : ℕ} (b : Cslib.BitString k) :
    Odd (oddBinVal b) ∧ oddBinVal b < 2 ^ (k + 1) := by
  refine ⟨⟨binVal b, by rw [oddBinVal]; ring⟩, ?_⟩
  have hlt := binVal_lt b
  rw [oddBinVal, pow_succ]
  omega

/-- Every odd natural number `< 2 ^ (k + 1)` is represented uniquely by a `k`-bit string via
`oddBinVal` (Section 3, `main.tex:129`). -/
theorem exists_unique_oddBinVal {k p : ℕ} (hp_odd : Odd p) (hp_lt : p < 2 ^ (k + 1)) :
    ∃! b : Cslib.BitString k, oddBinVal b = p := by
  rcases hp_odd with ⟨m, rfl⟩
  have hm : m < 2 ^ k := by
    rw [pow_succ] at hp_lt
    omega
  refine ⟨(Cslib.BitString.equivFin k).symm ⟨m, hm⟩, ?_, ?_⟩
  · simp [oddBinVal, binVal, add_comm]
  · intro b hb
    have hbm : binVal b = m := by
      rw [oddBinVal] at hb
      omega
    apply (Cslib.BitString.equivFin k).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext hbm

/-- **Odd-factor bit-length reduction and exclusion of trivial factorizations `(N, 1)`**
(Section 3, `main.tex:129`): if `N` is an `n`-bit odd integer (`2^(n-1) ≤ N < 2^n`, `n ≥ 2`), then
(1) every proper odd factorization `N = p * q` (`1 < p, 1 < q`) satisfies `2 < p < N / 2`,
`2 < q < N / 2`, and `p, q < 2^(n-1)`, so `p` and `q` are uniquely represented using `n - 2` free
qubits each (`n - 1` bits with bit `0` fixed to `1`); and (2) every zero-cost assignment in that
`(n - 2)`-qubit search space yields a nontrivial factorization (`1 < p < N` and `1 < q < N`),
excluding `(N, 1)` and `(1, N)`. -/
theorem odd_biprime_factor_bounds {N n : ℕ} (hn : 2 ≤ n) (hlow : 2 ^ (n - 1) ≤ N)
    (hhigh : N < 2 ^ n) :
    (∀ p q : ℕ, Odd p → Odd q → 1 < p → 1 < q → p * q = N →
      2 < p ∧ 2 * p < N ∧ 2 < q ∧ 2 * q < N ∧
      (∃! b_p : Cslib.BitString (n - 2), oddBinVal b_p = p) ∧
      (∃! b_q : Cslib.BitString (n - 2), oddBinVal b_q = q)) ∧
    (∀ b_p b_q : Cslib.BitString (n - 2),
      oddBinVal b_p < N ∧ oddBinVal b_q < N ∧
      (factorCost N (oddBinVal b_p) (oddBinVal b_q) = 0 →
        1 < oddBinVal b_p ∧ 1 < oddBinVal b_q ∧ oddBinVal b_p * oddBinVal b_q = N)) := by
  have hpow : n - 2 + 1 = n - 1 := by omega
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  constructor
  · intro p q hp_odd hq_odd hp1 hq1 hpq
    rcases hp_odd with ⟨mp, hmp⟩
    rcases hq_odd with ⟨mq, hmq⟩
    have hp3 : 3 ≤ p := by omega
    have hq3 : 3 ≤ q := by omega
    have h2p : 2 * p < N := by nlinarith
    have h2q : 2 * q < N := by nlinarith
    have hp_lt : p < 2 ^ (n - 2 + 1) := by
      rw [hpow]
      omega
    have hq_lt : q < 2 ^ (n - 2 + 1) := by
      rw [hpow]
      omega
    exact ⟨by omega, h2p, by omega, h2q,
      exists_unique_oddBinVal ⟨mp, hmp⟩ hp_lt,
      exists_unique_oddBinVal ⟨mq, hmq⟩ hq_lt⟩
  · intro b_p b_q
    have hbp : oddBinVal b_p < N := by
      have h1 := (oddBinVal_odd_and_lt b_p).2
      rw [hpow] at h1
      omega
    have hbq : oddBinVal b_q < N := by
      have h1 := (oddBinVal_odd_and_lt b_q).2
      rw [hpow] at h1
      omega
    refine ⟨hbp, hbq, fun h0 ↦ ?_⟩
    have hmul : oddBinVal b_p * oddBinVal b_q = N := (factorCost_eq_zero_iff N _ _).mp h0
    have hp_pos : 0 < oddBinVal b_p := by rw [oddBinVal]; omega
    have hq_pos : 0 < oddBinVal b_q := by rw [oddBinVal]; omega
    have hp_ne1 : oddBinVal b_p ≠ 1 := by
      intro h1; rw [h1, one_mul] at hmul; omega
    have hq_ne1 : oddBinVal b_q ≠ 1 := by
      intro h1; rw [h1, mul_one] at hmul; omega
    exact ⟨by omega, by omega, hmul⟩

/-- The affine spin-to-binary map `b = (s + 1)/2` inverts `bitToSpin`
(Section 3, `main.tex:129`). -/
theorem spinToBit_bitToSpin (b : Bool) : spinToBit (bitToSpin b) = bitVal ℝ b := by
  cases b <;> simp [spinToBit, bitToSpin, signVal_false, signVal_true, bitVal_false, bitVal_true]

/-- Entrywise diagonal formula for the single-qubit spin operator `spinOp i = -Z_i`. -/
theorem spinOp_apply {k : ℕ} (i : Fin k) (y z : Fin k → Bool) :
    spinOp i y z = if y = z then (bitToSpin (z i) : ℂ) else 0 := by
  simp only [spinOp, Matrix.neg_apply, pauliZPow_apply]
  split_ifs
  · have hdot : (Pi.single i true : Fin k → Bool) ⬝ᵥ z = z i := by
      rw [dotProduct]
      have hterm : ∀ j : Fin k, (Pi.single i true : Fin k → Bool) j * z j =
          if j = i then z i else 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [Pi.single_eq_same, ↓reduceIte]; cases z j <;> decide
        · simp [hji]
      simp_rw [hterm]
      simp
    rw [hdot, bitToSpin, Complex.ofReal_neg]
  · simp

/-- Entrywise diagonal formula for the binary projection operator `bitProj i = (I + S_i) / 2`. -/
theorem bitProj_apply {k : ℕ} (i : Fin k) (y z : Fin k → Bool) :
    bitProj i y z = if y = z then ((z i).toNat : ℂ) else 0 := by
  simp only [bitProj, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, spinOp_apply,
    smul_eq_mul]
  split_ifs with hyz
  · cases z i
    · simp [bitToSpin, signVal_false]
    · simp [bitToSpin, signVal_true]; norm_num
  · simp

/-- Entrywise diagonal formula for the odd-factor quantum operator `oddFactorOp vars`. -/
theorem oddFactorOp_apply {k m : ℕ} (vars : Fin m ↪ Fin k) (y z : Fin k → Bool) :
    oddFactorOp vars y z =
      if y = z then (oddBinVal (fun i : Fin m ↦ z (vars i)) : ℂ) else 0 := by
  simp only [oddFactorOp, Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply,
    Matrix.smul_apply, bitProj_apply, smul_eq_mul]
  split_ifs with hyz
  · rw [oddBinVal, binVal_eq_sum]
    push_cast
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']
    ring
  · simp

/-- **Exact diagonal form of the Pauli-spin factoring Hamiltonian** (Section 3, `main.tex:118–134`):
the matrix polynomial `factorHamiltonian N m l = (N I - P Q)²` constructed from `spinOp = -Z_i`
equals `Matrix.diagonal (fun x ↦ factorCost N (oddBinVal (fstBits x)) (oddBinVal (sndBits x)))`. -/
theorem factorHamiltonian_eq_diagonal (N m l : ℕ) :
    factorHamiltonian N m l =
      Matrix.diagonal fun x : Fin (m + l) → Bool ↦
        (factorCost N (oddBinVal (fstBits x)) (oddBinVal (sndBits x)) : ℂ) := by
  have hp : oddFactorOp (Fin.castAddEmb l) =
      Matrix.diagonal fun x : Fin (m + l) → Bool ↦ (oddBinVal (fstBits x) : ℂ) := by
    ext y z
    rw [oddFactorOp_apply, Matrix.diagonal_apply]
    split_ifs with hyz
    · subst hyz; rfl
    · rfl
  have hq : oddFactorOp (Fin.natAddEmb m) =
      Matrix.diagonal fun x : Fin (m + l) → Bool ↦ (oddBinVal (sndBits x) : ℂ) := by
    ext y z
    rw [oddFactorOp_apply, Matrix.diagonal_apply]
    split_ifs with hyz
    · subst hyz; rfl
    · rfl
  rw [factorHamiltonian, hp, hq, Matrix.diagonal_mul_diagonal]
  have hsub : (N : ℂ) • (1 : Matrix (Fin (m + l) → Bool) (Fin (m + l) → Bool) ℂ) -
      Matrix.diagonal (fun x ↦ (oddBinVal (fstBits x) : ℂ) * (oddBinVal (sndBits x) : ℂ)) =
      Matrix.diagonal fun x ↦
        ((N : ℂ) - (oddBinVal (fstBits x) : ℂ) * (oddBinVal (sndBits x) : ℂ)) := by
    ext y z
    by_cases hyz : y = z
    · subst hyz; simp
    · simp [hyz]
  rw [hsub, sq, Matrix.diagonal_mul_diagonal]
  ext y z
  by_cases hyz : y = z
  · subst hyz
    simp [factorCost, sq]
  · simp [hyz]

/-- `factorHamiltonian N m l` is Hermitian. -/
theorem factorHamiltonian_isHermitian (N m l : ℕ) :
    (factorHamiltonian N m l).IsHermitian := by
  rw [factorHamiltonian_eq_diagonal, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  ext y z
  by_cases hyz : y = z
  · subst hyz; simp
  · simp [hyz]

/-- `factorHamiltonian N m l` is positive semidefinite. -/
theorem factorHamiltonian_posSemidef (N m l : ℕ) :
    (factorHamiltonian N m l).PosSemidef := by
  rw [factorHamiltonian_eq_diagonal, Matrix.posSemidef_diagonal_iff]
  intro x
  exact Complex.zero_le_real.mpr (factorCost_nonneg N _ _)

/-- Computational basis states `|x⟩` are eigenvectors of `factorHamiltonian N m l` with
eigenvalue `factorCost N (oddBinVal (fstBits x)) (oddBinVal (sndBits x))`. -/
theorem factorHamiltonian_mulVec_ket (N m l : ℕ) (x : Fin (m + l) → Bool) :
    Matrix.toEuclideanCLM (n := Fin (m + l) → Bool) (𝕜 := ℂ) (factorHamiltonian N m l) (ket x) =
      (factorCost N (oddBinVal (fstBits x)) (oddBinVal (sndBits x)) : ℂ) • ket x := by
  ext y
  rw [Matrix.ofLp_toEuclideanCLM, factorHamiltonian_eq_diagonal, Matrix.mulVec_diagonal,
    PiLp.smul_apply, smul_eq_mul, ket_apply]
  split_ifs with hyx
  · subst hyx; ring
  · ring

/-- **QITE convergence to prime factorizations** (Section 3 Eq. (10), `main.tex:131–134`):
whenever `N` admits at least one odd factorization `(p, q)` fitting in `(m, l)` free bits,
evolving the uniform superposition `|+⋯+⟩` under `qiteState (factorHamiltonian N m l)` yields
measurement probability on the exact solution set `{x | p(x) * q(x) = N}` converging to `1`
as `τ → +∞`. -/
theorem qite_factorHamiltonian_tendsto_solutions (N m l : ℕ)
    (hsol : ∃ x : Fin (m + l) → Bool, oddBinVal (fstBits x) * oddBinVal (sndBits x) = N) :
    Tendsto
      (fun τ ↦ measureProb (qiteState (factorHamiltonian N m l) (uniformSuperposition (m + l)) τ)
        (Finset.univ.filter fun x : Fin (m + l) → Bool ↦
          oddBinVal (fstBits x) * oddBinVal (sndBits x) = N))
      atTop (𝓝 1) := by
  let f : (Fin (m + l) → Bool) → ℝ :=
    fun x ↦ factorCost N (oddBinVal (fstBits x)) (oddBinVal (sndBits x))
  have hinf : Finset.univ.inf' Finset.univ_nonempty f = 0 := by
    apply le_antisymm
    · rcases hsol with ⟨x₀, hx₀⟩
      calc
        Finset.univ.inf' Finset.univ_nonempty f ≤ f x₀ := Finset.inf'_le f (Finset.mem_univ x₀)
        _ = 0 := (factorCost_eq_zero_iff N _ _).mpr hx₀
    · exact Finset.le_inf' Finset.univ_nonempty f fun x _ ↦ factorCost_nonneg N _ _
  have hsupp : ∃ x : Fin (m + l) → Bool,
      f x = Finset.univ.inf' Finset.univ_nonempty f ∧
      (uniformSuperposition (m + l)).ofLp x ≠ 0 := by
    rcases hsol with ⟨x₀, hx₀⟩
    refine ⟨x₀, by rw [hinf]; exact (factorCost_eq_zero_iff N _ _).mpr hx₀, ?_⟩
    rw [uniformSuperposition_apply]
    have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ (m + l)) := Real.sqrt_pos.mpr (by positivity)
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')
  have hset : (Finset.univ.filter fun x : Fin (m + l) → Bool ↦
      f x = Finset.univ.inf' Finset.univ_nonempty f) =
      Finset.univ.filter fun x : Fin (m + l) → Bool ↦
        oddBinVal (fstBits x) * oddBinVal (sndBits x) = N := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinf, f, factorCost_eq_zero_iff]
  rw [factorHamiltonian_eq_diagonal, ← hset]
  exact tendsto_measureProb_qiteState_diagonal f (uniformSuperposition (m + l)) hsupp

end PrimeFactorizationEncoding

section WorkedExample15

/-- Cost function `H(x₀, x₁, x₂) = [15 - (4 x₁ + 2 x₀ + 1)(2 x₂ + 1)]²` for `N = 15 = 5 × 3`
(Section 4, `main.tex:156`). -/
@[expose] def h15Cost (x₀ x₁ x₂ : ℝ) : ℝ :=
  (15 - (4 * x₁ + 2 * x₀ + 1) * (2 * x₂ + 1)) ^ 2

/-- Expanded binary polynomial for `N = 15` (Section 4 Eq. (11), `main.tex:161`). -/
@[expose] def h15Binary (x₀ x₁ x₂ : ℝ) : ℝ :=
  196 - 52 * x₂ - 52 * x₀ - 56 * x₂ * x₀ - 96 * x₁ - 48 * x₂ * x₁ + 16 * x₀ * x₁ +
    128 * x₀ * x₁ * x₂

/-- Literal spin polynomial printed in Section 4 Eq. (12) (`main.tex:166`), containing a duplicate
`s₂ s₀` term (`+ 2 s₂ s₀ + 4 s₂ s₀`) where the second term should be `+ 4 s₂ s₁`. -/
@[expose] def h15SpinLiteral (s₀ s₁ s₂ : ℝ) : ℝ :=
  90 - 36 * s₂ - 40 * s₁ - 20 * s₀ + 2 * s₂ * s₀ + 4 * s₂ * s₀ + 20 * s₀ * s₁ +
    16 * s₀ * s₁ * s₂

/-- Repaired spin polynomial for `N = 15` (`+ 4 s₂ s₁` in place of `+ 4 s₂ s₀`, repairing
`main.tex:166`). -/
@[expose] def h15SpinRepaired (s₀ s₁ s₂ : ℝ) : ℝ :=
  90 - 36 * s₂ - 40 * s₁ - 20 * s₀ + 2 * s₂ * s₀ + 4 * s₂ * s₁ + 20 * s₀ * s₁ +
    16 * s₀ * s₁ * s₂

/-- Unique solution bit-string `x₀ = 0, x₁ = 1, x₂ = 1` (`|110⟩` in big-endian ket order,
Section 4 Eq. `\eqref{eq:sol}`, `main.tex:173–179`) encoding `5 × 3 = 15`. -/
@[expose] def sol15 : Fin 3 → Bool :=
  ![false, true, true]

/-- Quantum spin Hamiltonian for `N = 15` written explicitly as the Pauli-`Z` spin polynomial from
the repaired Eq. (12) (`main.tex:166, 170`). -/
@[expose] noncomputable def h15QuantumSpinPoly :
    Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  let s0 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := spinOp (0 : Fin 3)
  let s1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := spinOp (1 : Fin 3)
  let s2 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := spinOp (2 : Fin 3)
  (90 : ℂ) • (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) -
    (36 : ℂ) • s2 - (40 : ℂ) • s1 - (20 : ℂ) • s0 +
    (2 : ℂ) • (s2 * s0) + (4 : ℂ) • (s2 * s1) + (20 : ℂ) • (s0 * s1) +
    (16 : ℂ) • (s0 * s1 * s2)

/-- **Section 4 Eq. (11) (`main.tex:161`)**: exact binary expansion of `H(x₀, x₁, x₂)` for
idempotent binary variables `x_i² = x_i`. -/
theorem h15_binary_expansion {x₀ x₁ x₂ : ℝ} (h0 : x₀ ^ 2 = x₀) (h1 : x₁ ^ 2 = x₁)
    (h2 : x₂ ^ 2 = x₂) :
    h15Cost x₀ x₁ x₂ = h15Binary x₀ x₁ x₂ := by
  have hidem : ∀ {x : ℝ}, x ^ 2 = x → x = 0 ∨ x = 1 := fun {x} hx ↦ by
    rcases mul_eq_zero.mp (by linarith : x * (x - 1) = 0) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hidem h0 with rfl | rfl <;> rcases hidem h1 with rfl | rfl <;>
    rcases hidem h2 with rfl | rfl <;> norm_num [h15Cost, h15Binary]

/-- **Counterexample to literal Eq. (12) (`main.tex:166`)**: at the solution spin assignment
`(s₀, s₁, s₂) = (-1, 1, 1)` (corresponding to `x₀ = 0, x₁ = 1, x₂ = 1`), the literal printed
formula evaluates to `-8` rather than `0 = H(0, 1, 1)`. -/
theorem h15_spin_literal_counterexample :
    h15SpinLiteral (-1) 1 1 = -8 ∧
    h15Cost (spinToBit (-1)) (spinToBit 1) (spinToBit 1) = 0 ∧
    h15SpinLiteral (-1) 1 1 ≠ h15Cost (spinToBit (-1)) (spinToBit 1) (spinToBit 1) := by
  norm_num [h15SpinLiteral, h15Cost, spinToBit]

/-- **Sharp repair of Eq. (12) (`main.tex:166`)**: replacing `+ 4 s₂ s₀` with `+ 4 s₂ s₁` matches
`H((s₀ + 1)/2, (s₁ + 1)/2, (s₂ + 1)/2)` identically on all spin assignments `s_i ∈ {-1, 1}`. -/
theorem h15_spin_repaired_eq {s₀ s₁ s₂ : ℝ} (h0 : s₀ ^ 2 = 1) (h1 : s₁ ^ 2 = 1)
    (h2 : s₂ ^ 2 = 1) :
    h15SpinRepaired s₀ s₁ s₂ = h15Cost (spinToBit s₀) (spinToBit s₁) (spinToBit s₂) := by
  have hx0 : (spinToBit s₀) ^ 2 = spinToBit s₀ := by
    dsimp only [spinToBit]; linear_combination h0 / 4
  have hx1 : (spinToBit s₁) ^ 2 = spinToBit s₁ := by
    dsimp only [spinToBit]; linear_combination h1 / 4
  have hx2 : (spinToBit s₂) ^ 2 = spinToBit s₂ := by
    dsimp only [spinToBit]; linear_combination h2 / 4
  rw [h15_binary_expansion hx0 hx1 hx2]
  dsimp only [h15SpinRepaired, h15Binary, spinToBit]
  ring

/-- The explicit 3-qubit Pauli-spin polynomial `h15QuantumSpinPoly` coincides identically with
`factorHamiltonian 15 2 1` (`main.tex:166–170`). -/
theorem h15_quantumSpinPoly_eq_factorHamiltonian :
    h15QuantumSpinPoly = factorHamiltonian 15 2 1 := by
  rw [factorHamiltonian_eq_diagonal]
  ext y z
  have hdiag : ∀ i : Fin 3,
      spinOp i = Matrix.diagonal fun x : Fin 3 → Bool ↦ (bitToSpin (x i) : ℂ) := fun i ↦ by
    ext a b
    rw [spinOp_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  simp only [h15QuantumSpinPoly, hdiag, Matrix.diagonal_mul_diagonal]
  by_cases hyz : y = z
  · subst hyz
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq, smul_eq_mul, mul_one]
    have hsq : ∀ b : Bool, (bitToSpin b) ^ 2 = 1 := fun b ↦ by
      cases b <;> simp [bitToSpin, signVal_false, signVal_true]
    have hrep := h15_spin_repaired_eq (hsq (y 0)) (hsq (y 1)) (hsq (y 2))
    have hbit : ∀ b : Bool, (b.toNat : ℝ) = bitVal ℝ b := fun b ↦ by
      cases b <;> simp [bitVal_false, bitVal_true]
    have hcost : h15Cost (spinToBit (bitToSpin (y 0))) (spinToBit (bitToSpin (y 1)))
        (spinToBit (bitToSpin (y 2))) =
        factorCost 15 (oddBinVal (fstBits (a := 2) (b := 1) y))
          (oddBinVal (sndBits (a := 2) (b := 1) y)) := by
      rw [spinToBit_bitToSpin, spinToBit_bitToSpin, spinToBit_bitToSpin, h15Cost, factorCost]
      have hp : (oddBinVal (fstBits (a := 2) (b := 1) y) : ℝ) =
          4 * bitVal ℝ (y 1) + 2 * bitVal ℝ (y 0) + 1 := by
        rw [oddBinVal, binVal_eq_sum, Fin.sum_univ_two]
        simp only [fstBits_apply, Fin.val_zero, Fin.val_one]
        push_cast
        rw [hbit, hbit]
        ring
      have hq : (oddBinVal (sndBits (a := 2) (b := 1) y) : ℝ) =
          2 * bitVal ℝ (y 2) + 1 := by
        rw [oddBinVal, binVal_eq_sum, Fin.sum_univ_one]
        simp only [sndBits_apply, Fin.val_zero]
        push_cast
        rw [hbit]
        ring
      rw [hp, hq]
      norm_num
    have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) (hrep.trans hcost)
    rw [← hC]
    simp only [h15SpinRepaired]
    push_cast
    ring
  · simp [hyz]

/-- **Unique ground state and spectral gap `36` for `N = 15`** (Section 4, `main.tex:146–179`):
`sol15` encodes `(p, q) = (5, 3)` with `5 * 3 = 15`, is the unique zero-energy computational basis
state of `factorHamiltonian 15 2 1`, and every excited basis state has energy `≥ 36`. -/
theorem h15_unique_ground_state :
    oddBinVal (fstBits (a := 2) (b := 1) sol15) = 5 ∧
    oddBinVal (sndBits (a := 2) (b := 1) sol15) = 3 ∧
    (∀ x : Fin 3 → Bool,
      factorCost 15 (oddBinVal (fstBits (a := 2) (b := 1) x))
        (oddBinVal (sndBits (a := 2) (b := 1) x)) = 0 ↔ x = sol15) ∧
    (∀ x : Fin 3 → Bool, x ≠ sol15 →
      36 ≤ factorCost 15 (oddBinVal (fstBits (a := 2) (b := 1) x))
        (oddBinVal (sndBits (a := 2) (b := 1) x))) := by
  have hval : ∀ x : Fin 3 → Bool,
      oddBinVal (fstBits (a := 2) (b := 1) x) = 1 + 2 * (x 0).toNat + 4 * (x 1).toNat ∧
      oddBinVal (sndBits (a := 2) (b := 1) x) = 1 + 2 * (x 2).toNat := fun x ↦ by
    constructor
    · rw [oddBinVal, binVal_eq_sum, Fin.sum_univ_two]
      simp [fstBits_apply]; ring
    · rw [oddBinVal, binVal_eq_sum, Fin.sum_univ_one]
      simp [sndBits_apply]
  have hp5 : oddBinVal (fstBits (a := 2) (b := 1) sol15) = 5 := by
    rw [(hval sol15).1]; decide
  have hq3 : oddBinVal (sndBits (a := 2) (b := 1) sol15) = 3 := by
    rw [(hval sol15).2]; decide
  have hgap : ∀ x : Fin 3 → Bool, x ≠ sol15 →
      36 ≤ factorCost 15 (oddBinVal (fstBits (a := 2) (b := 1) x))
        (oddBinVal (sndBits (a := 2) (b := 1) x)) := by
    intro x hx
    rw [(hval x).1, (hval x).2, factorCost]
    have hnot : ¬ (x 0 = false ∧ x 1 = true ∧ x 2 = true) := by
      intro ⟨h0, h1, h2⟩
      apply hx
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> simp [hx0, hx1, hx2] at hnot ⊢ <;>
      norm_num
  refine ⟨hp5, hq3, fun x ↦ ?_, hgap⟩
  constructor
  · intro h0
    by_contra hne
    linarith [hgap x hne]
  · intro hx
    subst hx
    rw [hp5, hq3, factorCost]
    norm_num

/-- **Exact QITE success probability `> 90%` at `T = 1` for `N = 15`** (Section 4,
Eq. `\eqref{eq:sol}`, `main.tex:171–174`): measuring
`qiteState (factorHamiltonian 15 2 1) (uniformSuperposition 3) 1` returns the unique factorization
state `sol15` (`|110⟩`) with probability strictly exceeding `9/10`. -/
theorem h15_qite_prob_at_one_gt_ninety_percent :
    (9 / 10 : ℝ) <
      measureProb (qiteState (factorHamiltonian 15 2 1) (uniformSuperposition 3) 1) {sol15} := by
  let f : (Fin 3 → Bool) → ℝ := fun x ↦
    factorCost 15 (oddBinVal (fstBits (a := 2) (b := 1) x))
      (oddBinVal (sndBits (a := 2) (b := 1) x))
  have hH : (factorHamiltonian 15 2 1).IsHermitian := factorHamiltonian_isHermitian 15 2 1
  have hdiag : factorHamiltonian 15 2 1 = Matrix.diagonal fun x ↦ (f x : ℂ) :=
    factorHamiltonian_eq_diagonal 15 2 1
  have hprob : measureProb (qiteState (factorHamiltonian 15 2 1) (uniformSuperposition 3) 1)
      {sol15} =
      ‖(qiteUnnorm (factorHamiltonian 15 2 1) (uniformSuperposition 3) 1).ofLp sol15‖ ^ 2 /
      ‖qiteUnnorm (factorHamiltonian 15 2 1) (uniformSuperposition 3) 1‖ ^ 2 := by
    rw [qiteState_eq_inv_norm_smul hH, measureProb_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_pow,
      inv_mul_eq_div, measureProb, Finset.sum_singleton]
  have hcoord : ∀ x : Fin 3 → Bool,
      ‖(qiteUnnorm (factorHamiltonian 15 2 1) (uniformSuperposition 3) 1).ofLp x‖ ^ 2 =
      Real.exp (-2 * f x) * (1 / 8 : ℝ) := fun x ↦ by
    rw [hdiag, qiteUnnorm_diagonal_apply, uniformSuperposition_apply, norm_mul, mul_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      ← Real.exp_nat_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 3)]
    have h23 : ((2 : ℝ) ^ 3)⁻¹ = 1 / 8 := by norm_num
    rw [h23]
    congr 2; ring
  have hf0 : f sol15 = 0 := (h15_unique_ground_state.2.2.1 sol15).mpr rfl
  have hexp72 : Real.exp (-72 : ℝ) ≤ 1 / 73 := by
    have h73 : (73 : ℝ) ≤ Real.exp 72 := by linarith [Real.add_one_le_exp (72 : ℝ)]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h73
  have hrest_le :
      ∑ x ∈ ({sol15} : Finset (Fin 3 → Bool))ᶜ, Real.exp (-2 * f x) ≤ 7 / 73 := by
    have hterm : ∀ x ∈ ({sol15} : Finset (Fin 3 → Bool))ᶜ, Real.exp (-2 * f x) ≤ 1 / 73 := by
      intro x hx
      have hne : x ≠ sol15 := by simpa using hx
      have h36 : 36 ≤ f x := h15_unique_ground_state.2.2.2 x hne
      calc
        Real.exp (-2 * f x) ≤ Real.exp (-72) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 / 73 := hexp72
    have hcard : (({sol15} : Finset (Fin 3 → Bool))ᶜ).card = 7 := by
      rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      norm_num
    calc
      ∑ x ∈ ({sol15} : Finset (Fin 3 → Bool))ᶜ, Real.exp (-2 * f x)
          ≤ ∑ _x ∈ ({sol15} : Finset (Fin 3 → Bool))ᶜ, (1 / 73 : ℝ) := Finset.sum_le_sum hterm
      _ = 7 / 73 := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  have htot : ‖qiteUnnorm (factorHamiltonian 15 2 1) (uniformSuperposition 3) 1‖ ^ 2 =
      (1 + ∑ x ∈ ({sol15} : Finset (Fin 3 → Bool))ᶜ, Real.exp (-2 * f x)) * (1 / 8 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_sum_compl {sol15}, Finset.sum_singleton,
      hcoord sol15, hf0, mul_zero, Real.exp_zero]
    simp_rw [hcoord, ← Finset.sum_mul, ← add_mul]
  have hnum : ‖(qiteUnnorm (factorHamiltonian 15 2 1) (uniformSuperposition 3) 1).ofLp sol15‖ ^ 2 =
      1 * (1 / 8 : ℝ) := by
    rw [hcoord sol15, hf0, mul_zero, Real.exp_zero]
  have hden_pos : 0 < 1 + ∑ x ∈ ({sol15} : Finset (Fin 3 → Bool))ᶜ, Real.exp (-2 * f x) := by
    have hnn : 0 ≤ ∑ x ∈ ({sol15} : Finset (Fin 3 → Bool))ᶜ, Real.exp (-2 * f x) :=
      Finset.sum_nonneg fun x _ ↦ (Real.exp_pos _).le
    linarith
  rw [hprob, hnum, htot, mul_div_mul_right _ _ (by norm_num : (1 / 8 : ℝ) ≠ 0),
    lt_div_iff₀ hden_pos]
  linarith

/-- Large-`τ` QITE evolution for `N = 15` converges in norm to the unique solution ket `|110⟩`
(`sol15`, Section 4 Eq. `\eqref{eq:sol}`, `main.tex:173`). -/
theorem h15_qite_tendsto_ket_sol15 :
    Tendsto (qiteState (factorHamiltonian 15 2 1) (uniformSuperposition 3))
      atTop (𝓝 (ket sol15)) := by
  let f : (Fin 3 → Bool) → ℝ := fun x ↦
    factorCost 15 (oddBinVal (fstBits (a := 2) (b := 1) x))
      (oddBinVal (sndBits (a := 2) (b := 1) x))
  rw [factorHamiltonian_eq_diagonal]
  refine tendsto_qiteState_diagonal_unique f (uniformSuperposition 3) sol15 ?_ ?_
  · intro y hy
    have h0 : f sol15 = 0 := (h15_unique_ground_state.2.2.1 sol15).mpr rfl
    have h36 : 36 ≤ f y := h15_unique_ground_state.2.2.2 y hy
    linarith
  · rw [uniformSuperposition_apply]
    exact ⟨inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)), Complex.ofReal_im _⟩

end WorkedExample15

section AppendixBComplexity

/-- Index set of strictly ordered pairs `(i, j)` in `Fin n × Fin n` with `i < j`. -/
@[expose] def pairLT (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij : Fin n × Fin n ↦ ij.1 < ij.2

/-- Exact cardinality `2 * (pairLT n).card = n * (n - 1)`. -/
theorem two_mul_card_pairLT (n : ℕ) : 2 * (pairLT n).card = n * (n - 1) := by
  let gt : Finset (Fin n × Fin n) := Finset.univ.filter fun ij : Fin n × Fin n ↦ ij.2 < ij.1
  let diag : Finset (Fin n × Fin n) := Finset.univ.filter fun ij : Fin n × Fin n ↦ ij.1 = ij.2
  have hgt_card : gt.card = (pairLT n).card := by
    refine Finset.card_bij (fun ij _ ↦ (ij.2, ij.1)) ?_ ?_ ?_
    · intro ij hij
      simp only [gt, pairLT, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      exact hij
    · intro a _ b _ hab
      rcases Prod.mk.inj hab with ⟨h1, h2⟩
      exact Prod.ext h2 h1
    · intro ij hij
      refine ⟨(ij.2, ij.1), ?_, rfl⟩
      simp only [gt, pairLT, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      exact hij
  have hdiag_card : diag.card = n := by
    have hbij : diag.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun (ij : Fin n × Fin n) _ ↦ ij.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Prod.ext hab (by rw [← ha, hab, hb])
      · intro i _
        exact ⟨(i, i), by simp [diag], rfl⟩
    simpa using hbij
  have hdisj1 : Disjoint (pairLT n) gt := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    simp only [pairLT, gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hdisj2 : Disjoint (pairLT n ∪ gt) diag := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    simp only [Finset.mem_union, pairLT, gt, diag, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with hlt | hgt
    · exact ne_of_lt hlt h2
    · exact ne_of_gt hgt h2
  have hunion : (pairLT n ∪ gt) ∪ diag = Finset.univ := by
    ext ij
    simp only [Finset.mem_union, pairLT, gt, diag, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy ij.1 ij.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    hgt_card, hdiag_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  cases n with
  | zero => simp [pairLT]
  | succ m =>
    have hmul : (m + 1) * (m + 1 - 1) = (m + 1) * m := by simp
    rw [hmul]
    nlinarith

/-- Exact cardinality `(pairLT n).card = n * (n - 1) / 2` (Appendix B, `main.tex:411`). -/
theorem card_pairLT (n : ℕ) : (pairLT n).card = n * (n - 1) / 2 := by
  have h := two_mul_card_pairLT n
  omega

/-- Auxiliary expansion of the square of a binary-weighted sum `(∑_i 2^i b_i)²` using
`b_i² = b_i`. -/
private theorem sq_binary_sum (n : ℕ) {b : Fin n → ℝ} (hb : ∀ i, b i ^ 2 = b i) :
    (∑ i : Fin n, (2 : ℝ) ^ i.val * b i) ^ 2 =
      (∑ i : Fin n, (2 : ℝ) ^ (2 * i.val) * b i) +
      ∑ ij ∈ pairLT n, (2 * (2 : ℝ) ^ (ij.1.val + ij.2.val)) * b ij.1 * b ij.2 := by
  have hsq : (∑ i : Fin n, (2 : ℝ) ^ i.val * b i) ^ 2 =
      ∑ ij : Fin n × Fin n, ((2 : ℝ) ^ ij.1.val * b ij.1) * ((2 : ℝ) ^ ij.2.val * b ij.2) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    rfl
  rw [hsq]
  let gt : Finset (Fin n × Fin n) := Finset.univ.filter fun ij : Fin n × Fin n ↦ ij.2 < ij.1
  let diag : Finset (Fin n × Fin n) := Finset.univ.filter fun ij : Fin n × Fin n ↦ ij.1 = ij.2
  have hdisj1 : Disjoint (pairLT n) gt := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    simp only [pairLT, gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hdisj2 : Disjoint (pairLT n ∪ gt) diag := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    simp only [Finset.mem_union, pairLT, gt, diag, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with hlt | hgt
    · exact ne_of_lt hlt h2
    · exact ne_of_gt hgt h2
  have hunion : (pairLT n ∪ gt) ∪ diag = Finset.univ := by
    ext ij
    simp only [Finset.mem_union, pairLT, gt, diag, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy ij.1 ij.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hdiag : ∑ ij ∈ diag, ((2 : ℝ) ^ ij.1.val * b ij.1) * ((2 : ℝ) ^ ij.2.val * b ij.2) =
      ∑ i : Fin n, (2 : ℝ) ^ (2 * i.val) * b i := by
    refine Finset.sum_bij (fun ij _ ↦ ij.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b' hb' hab
      simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
      exact Prod.ext hab (by rw [← ha, hab, hb'])
    · intro i _; exact ⟨(i, i), by simp [diag], rfl⟩
    · intro ij hij
      simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      rw [hij]
      have h2pow : (2 : ℝ) ^ ij.2.val * (2 : ℝ) ^ ij.2.val = (2 : ℝ) ^ (2 * ij.2.val) := by
        rw [← pow_add, two_mul]
      calc
        ((2 : ℝ) ^ ij.2.val * b ij.2) * ((2 : ℝ) ^ ij.2.val * b ij.2)
            = ((2 : ℝ) ^ ij.2.val * (2 : ℝ) ^ ij.2.val) * (b ij.2 ^ 2) := by ring
        _ = (2 : ℝ) ^ (2 * ij.2.val) * b ij.2 := by rw [h2pow, hb ij.2]
  have hgt : ∑ ij ∈ gt, ((2 : ℝ) ^ ij.1.val * b ij.1) * ((2 : ℝ) ^ ij.2.val * b ij.2) =
      ∑ ij ∈ pairLT n, ((2 : ℝ) ^ ij.1.val * b ij.1) * ((2 : ℝ) ^ ij.2.val * b ij.2) := by
    refine Finset.sum_bij (fun ij _ ↦ (ij.2, ij.1)) ?_ ?_ ?_ ?_
    · intro ij hij
      simp only [gt, pairLT, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      exact hij
    · intro a _ b' _ hab
      rcases Prod.mk.inj hab with ⟨h1, h2⟩
      exact Prod.ext h2 h1
    · intro ij hij
      refine ⟨(ij.2, ij.1), ?_, rfl⟩
      simp only [gt, pairLT, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      exact hij
    · intro ij _; ring
  rw [hdiag, hgt, ← two_mul, add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [pow_add]
  ring

/-- **Exact 5-family algebraic expansion of the `n`-bit factoring Hamiltonian**
(Appendix B, `main.tex:409–411`): for idempotent binary variables `p_i² = p_i`, `q_j² = q_j`,
`[N - (∑ 2^i p_i)(∑ 2^j q_j)]²` expands identically into a constant term plus the four monomial
families `p_i q_j`, `p_i q_j q_k` (`j < k`), `p_i p_j q_k` (`i < j`), and `p_i p_j q_k q_l`
(`i < j, k < l`). -/
theorem binary_factor_cost_expansion (N : ℝ) (n : ℕ) {p q : Fin n → ℝ}
    (hp : ∀ i, p i ^ 2 = p i) (hq : ∀ j, q j ^ 2 = q j) :
    (N - (∑ i : Fin n, (2 : ℝ) ^ i.val * p i) * (∑ j : Fin n, (2 : ℝ) ^ j.val * q j)) ^ 2 =
      N ^ 2
      + ∑ i : Fin n, ∑ j : Fin n,
          (((2 : ℝ) ^ (2 * i.val + 2 * j.val) - 2 * N * (2 : ℝ) ^ (i.val + j.val)) * p i * q j)
      + ∑ i : Fin n, ∑ jk ∈ pairLT n,
          ((2 * (2 : ℝ) ^ (2 * i.val + jk.1.val + jk.2.val)) * p i * q jk.1 * q jk.2)
      + ∑ ij ∈ pairLT n, ∑ k : Fin n,
          ((2 * (2 : ℝ) ^ (ij.1.val + ij.2.val + 2 * k.val)) * p ij.1 * p ij.2 * q k)
      + ∑ ij ∈ pairLT n, ∑ kl ∈ pairLT n,
          ((4 * (2 : ℝ) ^ (ij.1.val + ij.2.val + kl.1.val + kl.2.val)) *
            p ij.1 * p ij.2 * q kl.1 * q kl.2) := by
  set P : ℝ := ∑ i : Fin n, (2 : ℝ) ^ i.val * p i
  set Q : ℝ := ∑ j : Fin n, (2 : ℝ) ^ j.val * q j
  have h1 : (N - P * Q) ^ 2 = N ^ 2 - 2 * N * (P * Q) + P ^ 2 * Q ^ 2 := by ring
  rw [h1, sq_binary_sum n hp, sq_binary_sum n hq]
  set A1 : ℝ := ∑ i : Fin n, (2 : ℝ) ^ (2 * i.val) * p i
  set A2 : ℝ := ∑ ij ∈ pairLT n, (2 * (2 : ℝ) ^ (ij.1.val + ij.2.val)) * p ij.1 * p ij.2
  set B1 : ℝ := ∑ j : Fin n, (2 : ℝ) ^ (2 * j.val) * q j
  set B2 : ℝ := ∑ kl ∈ pairLT n, (2 * (2 : ℝ) ^ (kl.1.val + kl.2.val)) * q kl.1 * q kl.2
  have hPQ : 2 * N * (P * Q) =
      ∑ i : Fin n, ∑ j : Fin n, (2 * N * (2 : ℝ) ^ (i.val + j.val)) * p i * q j := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]; ring
  have hA1B1 : A1 * B1 =
      ∑ i : Fin n, ∑ j : Fin n, (2 : ℝ) ^ (2 * i.val + 2 * j.val) * p i * q j := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]; ring
  have hA1B2 : A1 * B2 =
      ∑ i : Fin n, ∑ jk ∈ pairLT n,
        (2 * (2 : ℝ) ^ (2 * i.val + jk.1.val + jk.2.val)) * p i * q jk.1 * q jk.2 := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun jk _ ↦ ?_
    rw [pow_add, pow_add]; ring
  have hA2B1 : A2 * B1 =
      ∑ ij ∈ pairLT n, ∑ k : Fin n,
        (2 * (2 : ℝ) ^ (ij.1.val + ij.2.val + 2 * k.val)) * p ij.1 * p ij.2 * q k := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add, pow_add]; ring
  have hA2B2 : A2 * B2 =
      ∑ ij ∈ pairLT n, ∑ kl ∈ pairLT n,
        (4 * (2 : ℝ) ^ (ij.1.val + ij.2.val + kl.1.val + kl.2.val)) *
          p ij.1 * p ij.2 * q kl.1 * q kl.2 := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ Finset.sum_congr rfl fun kl _ ↦ ?_
    have hpow : (2 : ℝ) ^ (ij.1.val + ij.2.val + kl.1.val + kl.2.val) =
        (2 : ℝ) ^ (ij.1.val + ij.2.val) * (2 : ℝ) ^ (kl.1.val + kl.2.val) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  have hcomb : A1 * B1 - 2 * N * (P * Q) =
      ∑ i : Fin n, ∑ j : Fin n,
        (((2 : ℝ) ^ (2 * i.val + 2 * j.val) - 2 * N * (2 : ℝ) ^ (i.val + j.val)) * p i * q j) := by
    rw [hA1B1, hPQ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hprod : (A1 + A2) * (B1 + B2) = A1 * B1 + A1 * B2 + A2 * B1 + A2 * B2 := by ring
  rw [hprod]
  linear_combination hcomb + hA1B2 + hA2B1 + hA2B2

/-- Exact number of binary monomials in the `n`-bit factoring Hamiltonian:
`[n(n + 1)/2]² + 1` (Appendix B, `main.tex:411`). -/
@[expose] def hamiltonianTermCount (n : ℕ) : ℕ :=
  (n * (n + 1) / 2) ^ 2 + 1

/-- Exact number of Pauli-`Z` spin monomials of register degree `≤ 2` in each `n`-bit factor:
`[1 + n(n + 1)/2]²`. -/
@[expose] def spinBasisTermCount (n : ℕ) : ℕ :=
  (1 + n * (n + 1) / 2) ^ 2

/-- Number of circuits evaluated per iteration to compute the `C` vector for `n d` parameters
(Appendix B, `main.tex:413`). -/
@[expose] def circuitsForC (n d : ℕ) : ℕ :=
  (n * d) * hamiltonianTermCount n

/-- Number of circuits evaluated per iteration to compute the `M` matrix for `n d` parameters
(Appendix B, `main.tex:413`). -/
@[expose] def circuitsForM (n d : ℕ) : ℕ :=
  (n * d) ^ 2

/-- Total number of circuits evaluated per iteration of QITE (Appendix B, `main.tex:413`). -/
@[expose] def circuitsPerIteration (n d : ℕ) : ℕ :=
  circuitsForC n d + circuitsForM n d

/-- Total number of circuits evaluated per iteration using `2 n d` parameters and the full
spin-basis term count `spinBasisTermCount n`. -/
@[expose] def circuitsPerIterationSpin (n d : ℕ) : ℕ :=
  (2 * n * d) * spinBasisTermCount n + (2 * n * d) ^ 2

/-- **Exact 5-family monomial cardinality breakdown** (Appendix B, `main.tex:411`):
the five disjoint index families have cardinalities `1`, `n²`, `n²(n - 1)/2`, `n²(n - 1)/2`, and
`n²(n - 1)²/4`, summing identically to `[n(n + 1)/2]² + 1`. -/
theorem hamiltonianTermCount_eq_five_families (n : ℕ) :
    Fintype.card (Fin n × Fin n) = n ^ 2 ∧
    Fintype.card (Fin n) * (pairLT n).card = n ^ 2 * (n - 1) / 2 ∧
    (pairLT n).card * Fintype.card (Fin n) = n ^ 2 * (n - 1) / 2 ∧
    (pairLT n).card * (pairLT n).card = n ^ 2 * (n - 1) ^ 2 / 4 ∧
    1 + Fintype.card (Fin n × Fin n) + Fintype.card (Fin n) * (pairLT n).card +
      (pairLT n).card * Fintype.card (Fin n) + (pairLT n).card * (pairLT n).card =
      hamiltonianTermCount n := by
  have h2p : 2 * (pairLT n).card = n * (n - 1) := two_mul_card_pairLT n
  have h2tri : 2 * (n + (pairLT n).card) = n * (n + 1) := by
    cases n with
    | zero => simp [pairLT]
    | succ m =>
      have h1 : (m + 1) * (m + 1 - 1) = (m + 1) * m := by simp
      rw [h1] at h2p
      nlinarith
  have htri : n + (pairLT n).card = n * (n + 1) / 2 := by omega
  have hcard1 : Fintype.card (Fin n × Fin n) = n ^ 2 := by
    simp [Fintype.card_prod, sq]
  have hcard2 : Fintype.card (Fin n) * (pairLT n).card = n ^ 2 * (n - 1) / 2 := by
    rw [Fintype.card_fin]
    have hmul : 2 * (n * (pairLT n).card) = n ^ 2 * (n - 1) := by
      calc
        2 * (n * (pairLT n).card) = n * (2 * (pairLT n).card) := by ring
        _ = n * (n * (n - 1)) := by rw [h2p]
        _ = n ^ 2 * (n - 1) := by ring
    omega
  have hcard3 : (pairLT n).card * Fintype.card (Fin n) = n ^ 2 * (n - 1) / 2 := by
    rw [mul_comm, hcard2]
  have hcard4 : (pairLT n).card * (pairLT n).card = n ^ 2 * (n - 1) ^ 2 / 4 := by
    have hmul : 4 * ((pairLT n).card * (pairLT n).card) = n ^ 2 * (n - 1) ^ 2 := by
      calc
        4 * ((pairLT n).card * (pairLT n).card) =
            (2 * (pairLT n).card) * (2 * (pairLT n).card) := by ring
        _ = (n * (n - 1)) * (n * (n - 1)) := by rw [h2p]
        _ = n ^ 2 * (n - 1) ^ 2 := by ring
    omega
  refine ⟨hcard1, hcard2, hcard3, hcard4, ?_⟩
  rw [hamiltonianTermCount, ← htri, hcard1, Fintype.card_fin]
  ring

/-- Non-asymptotic upper bound `hamiltonianTermCount n ≤ 2 * n^4` for all `n ≥ 1`. -/
theorem hamiltonianTermCount_le {n : ℕ} (hn : 1 ≤ n) :
    hamiltonianTermCount n ≤ 2 * n ^ 4 := by
  have htri : n * (n + 1) / 2 ≤ n ^ 2 := by
    have h1 : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
    omega
  have hsq : (n * (n + 1) / 2) ^ 2 ≤ n ^ 4 := by
    calc
      (n * (n + 1) / 2) ^ 2 ≤ (n ^ 2) ^ 2 := Nat.pow_le_pow_left htri 2
      _ = n ^ 4 := by ring
  have h1n : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
  rw [hamiltonianTermCount]
  omega

/-- Non-asymptotic upper bound `spinBasisTermCount n ≤ 4 * n^4` for all `n ≥ 1`. -/
theorem spinBasisTermCount_le {n : ℕ} (hn : 1 ≤ n) :
    spinBasisTermCount n ≤ 4 * n ^ 4 := by
  have htri : 1 + n * (n + 1) / 2 ≤ 2 * n ^ 2 := by
    have h1 : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
    have h2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
    omega
  calc
    spinBasisTermCount n = (1 + n * (n + 1) / 2) ^ 2 := rfl
    _ ≤ (2 * n ^ 2) ^ 2 := Nat.pow_le_pow_left htri 2
    _ = 4 * n ^ 4 := by ring

/-- The number of Hamiltonian terms scales as `O(n⁴)` (Appendix B, `main.tex:411`). -/
theorem hamiltonianTermCount_isBigO :
    (fun n : ℕ ↦ (hamiltonianTermCount n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 4 := by
  refine Asymptotics.IsBigO.of_bound (2 : ℝ) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hamiltonianTermCount_le hn

/-- Evaluating the `C` vector requires `O(n⁵ d)` circuits per iteration
(Appendix B, `main.tex:413`). -/
theorem circuitsForC_isBigO (d : ℕ → ℕ) :
    (fun n : ℕ ↦ (circuitsForC n (d n) : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 5 * (d n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (2 : ℝ) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hle : hamiltonianTermCount n ≤ 2 * n ^ 4 := hamiltonianTermCount_le hn
  have hnat : circuitsForC n (d n) ≤ 2 * (n ^ 5 * d n) := by
    calc
      circuitsForC n (d n) = (n * d n) * hamiltonianTermCount n := rfl
      _ ≤ (n * d n) * (2 * n ^ 4) := Nat.mul_le_mul_left _ hle
      _ = 2 * (n ^ 5 * d n) := by ring
  exact_mod_cast hnat

/-- Evaluating the `M` matrix requires `O(n² d²)` circuits per iteration
(Appendix B, `main.tex:413`). -/
theorem circuitsForM_isBigO (d : ℕ → ℕ) :
    (fun n : ℕ ↦ (circuitsForM n (d n) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 * (d n : ℝ) ^ 2 := by
  refine Asymptotics.IsBigO.of_bound (1 : ℝ) ?_
  filter_upwards with n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  simp only [circuitsForM, Nat.cast_pow, Nat.cast_mul, one_mul, mul_pow, le_refl]

/-- Explicit non-asymptotic per-iteration circuit bound: if `n ≥ 1` and `d ≤ c * n³`, then
`circuitsPerIteration n d ≤ (2 + c) * n⁵ * d` (Abstract, §§1 & 3, Appendix B). -/
theorem circuitsPerIteration_explicit_bound {n d c : ℕ} (hn : 1 ≤ n) (hd : d ≤ c * n ^ 3) :
    circuitsPerIteration n d ≤ (2 + c) * n ^ 5 * d := by
  have hC : circuitsForC n d ≤ 2 * n ^ 5 * d := by
    calc
      circuitsForC n d = (n * d) * hamiltonianTermCount n := rfl
      _ ≤ (n * d) * (2 * n ^ 4) := Nat.mul_le_mul_left _ (hamiltonianTermCount_le hn)
      _ = 2 * n ^ 5 * d := by ring
  have hM : circuitsForM n d ≤ c * n ^ 5 * d := by
    calc
      circuitsForM n d = (n ^ 2 * d) * d := by rw [circuitsForM]; ring
      _ ≤ (n ^ 2 * d) * (c * n ^ 3) := Nat.mul_le_mul_left _ hd
      _ = c * n ^ 5 * d := by ring
  calc
    circuitsPerIteration n d = circuitsForC n d + circuitsForM n d := rfl
    _ ≤ 2 * n ^ 5 * d + c * n ^ 5 * d := Nat.add_le_add hC hM
    _ = (2 + c) * n ^ 5 * d := by ring

/-- **Main per-iteration circuit complexity theorem** (Abstract `main.tex:52`, Section 1
`main.tex:65`, Section 3 `main.tex:135`, Appendix B `main.tex:413`):
when circuit depth grows at most as `d(n) = O(n³)`, the total number of quantum circuits
evaluated in each iteration of QITE scales as `O(n⁵ d(n))`. -/
theorem circuitsPerIteration_isBigO {d : ℕ → ℕ}
    (hd : (fun n : ℕ ↦ (d n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 3) :
    (fun n : ℕ ↦ (circuitsPerIteration n (d n) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 5 * (d n : ℝ) := by
  have hC := circuitsForC_isBigO d
  have hM : (fun n : ℕ ↦ (circuitsForM n (d n) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 5 * (d n : ℝ) := by
    rcases Asymptotics.isBigO_iff.mp hd with ⟨c, hc⟩
    refine Asymptotics.IsBigO.of_bound (max c 0) ?_
    filter_upwards [hc] with n hcn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hcn
    have hcn' : (d n : ℝ) ≤ max c 0 * (n : ℝ) ^ 3 :=
      hcn.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity))
    have hM_eq : (circuitsForM n (d n) : ℝ) = ((n : ℝ) ^ 2 * (d n : ℝ)) * (d n : ℝ) := by
      simp [circuitsForM]; ring
    rw [hM_eq]
    calc
      ((n : ℝ) ^ 2 * (d n : ℝ)) * (d n : ℝ)
          ≤ ((n : ℝ) ^ 2 * (d n : ℝ)) * (max c 0 * (n : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hcn' (by positivity)
      _ = max c 0 * ((n : ℝ) ^ 5 * (d n : ℝ)) := by ring
  simpa only [circuitsPerIteration, Nat.cast_add] using hC.add hM

/-- The same `O(n⁵ d)` per-iteration scaling holds for `2 n d` parameters and the full
spin-basis Pauli-`Z` term count `spinBasisTermCount n`. -/
theorem circuitsPerIterationSpin_isBigO {d : ℕ → ℕ}
    (hd : (fun n : ℕ ↦ (d n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 3) :
    (fun n : ℕ ↦ (circuitsPerIterationSpin n (d n) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 5 * (d n : ℝ) := by
  rcases Asymptotics.isBigO_iff.mp hd with ⟨c, hc⟩
  refine Asymptotics.IsBigO.of_bound (8 + 4 * max c 0) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hc] with n hn hcn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hcn
  have hcn' : (d n : ℝ) ≤ max c 0 * (n : ℝ) ^ 3 :=
    hcn.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity))
  have hS : (spinBasisTermCount n : ℝ) ≤ 4 * (n : ℝ) ^ 4 := by
    exact_mod_cast spinBasisTermCount_le hn
  have hpart1 : (2 * (n : ℝ) * (d n : ℝ)) * (spinBasisTermCount n : ℝ) ≤
      8 * ((n : ℝ) ^ 5 * (d n : ℝ)) := by
    calc
      (2 * (n : ℝ) * (d n : ℝ)) * (spinBasisTermCount n : ℝ)
          ≤ (2 * (n : ℝ) * (d n : ℝ)) * (4 * (n : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 8 * ((n : ℝ) ^ 5 * (d n : ℝ)) := by ring
  have hpart2 : (2 * (n : ℝ) * (d n : ℝ)) ^ 2 ≤ 4 * max c 0 * ((n : ℝ) ^ 5 * (d n : ℝ)) := by
    calc
      (2 * (n : ℝ) * (d n : ℝ)) ^ 2 = (4 * (n : ℝ) ^ 2 * (d n : ℝ)) * (d n : ℝ) := by ring
      _ ≤ (4 * (n : ℝ) ^ 2 * (d n : ℝ)) * (max c 0 * (n : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hcn' (by positivity)
      _ = 4 * max c 0 * ((n : ℝ) ^ 5 * (d n : ℝ)) := by ring
  simp only [circuitsPerIterationSpin, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linarith

end AppendixBComplexity

section NonVacuityWitness

/-- **Unconditional non-degenerate joint-hypothesis witness**: on the 3-qubit factoring instance
`N = 15 = 5 × 3` with a 1-layer entangling `R_y`+CNOT circuit (`6` parameters, linear CNOT chain
`[(0, 1), (1, 2)]`), all hypotheses of the paper's QITE dynamics, ground-state convergence,
real-amplitude QFI–gradient equivalence, uniform initialization, and `> 90%` `T = 1` probability
theorems are jointly inhabited. -/
theorem nonvacuity_qite_and_variational_qfi_for_15 :
    let H := factorHamiltonian 15 2 1
    let pairs : List { p : Fin 3 × Fin 3 // p.1 ≠ p.2 } :=
      [⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩]
    let θ₀ : Fin 2 × Fin 3 → ℝ := Function.uncurry (uniformInitAngles 3 1)
    let ψ : (Fin 2 × Fin 3 → ℝ) → Qubits 3 := fun φ ↦ ansatzState 3 pairs 1 (Function.curry φ)
    let dψ : Fin 2 × Fin 3 → Qubits 3 :=
      fun p ↦ deriv (fun t : ℝ ↦ ψ (Function.update θ₀ p t)) (θ₀ p)
    H.IsHermitian ∧
    H.PosSemidef ∧
    ψ θ₀ = uniformSuperposition 3 ∧
    IsRealAmplitude (ψ θ₀) ∧
    ‖ψ θ₀‖ = 1 ∧
    qfiMatrix (ψ θ₀) dψ = (4 : ℝ) • mclachlanMatrix dψ ∧
    (9 / 10 : ℝ) < measureProb (qiteState H (ψ θ₀) 1) {sol15} := by
  intro H pairs θ₀ ψ dψ
  have hH : H.IsHermitian := factorHamiltonian_isHermitian 15 2 1
  have hpsd : H.PosSemidef := factorHamiltonian_posSemidef 15 2 1
  have hinit : ψ θ₀ = uniformSuperposition 3 := by
    change ansatzState 3 pairs 1 (Function.curry (Function.uncurry (uniformInitAngles 3 1))) = _
    rw [Function.curry_uncurry]
    exact ansatzState_uniform_init 3 pairs 1
  have hreal : IsRealAmplitude (ψ θ₀) := isRealAmplitude_ansatzState 3 pairs 1 _
  have hnorm : ‖ψ θ₀‖ = 1 := norm_ansatzState 3 pairs 1 _
  have hqfi : qfiMatrix (ψ θ₀) dψ = (4 : ℝ) • mclachlanMatrix dψ :=
    (ansatzState_mclachlan_iff_qfi_gradient 3 pairs 1 hH θ₀ 0).1
  have hprob : (9 / 10 : ℝ) < measureProb (qiteState H (ψ θ₀) 1) {sol15} := by
    rw [hinit]
    exact h15_qite_prob_at_one_gt_ninety_percent
  exact ⟨hH, hpsd, hinit, hreal, hnorm, hqfi, hprob⟩

end NonVacuityWitness

end Papers.arxiv_2107_10196
