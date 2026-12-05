module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Vargas-Calderón, Nicolas Parra-A.,
   Herbert Vinck-Posada, Fabio A. González, "Many-Qudit representation for the Travelling
   Salesman Problem Optimisation", arXiv:2102.13298, https://arxiv.org/abs/2102.13298, DOI:
   https://doi.org/10.7566/JPSJ.90.114002. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.QUBO
public import Papers.arxiv_2102_13298.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QUBO and Ising Spin-Glass Formulation of the Travelling Salesman Problem

Section II (`\label{sec:tspqubo}`, `70060.tex:86–112`) of Vargas-Calderón et al.
(`arXiv:2102.13298`), formalized on canonical `PaperLib.Optimization.QUBO` and
`PaperLib.Optimization.IsingForm` carriers under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2102.13298».tspTourQUBO`, `Papers.«arxiv-2102.13298».tspQUBO`,
  `Papers.«arxiv-2102.13298».tspQUBOUnscaled`: the QUBO objective Eq. (1)
  (`\label{eq:qubohamiltonianzvar}`, `70060.tex:94–100`) on `N²` binary variables `z_{i,α}`, both
  with general constraint penalty multiplier `lam` and at unit penalty `lam = 1`.
* `Papers.«arxiv-2102.13298».tspIsing`, `Papers.«arxiv-2102.13298».tspIsingHamiltonian`: the
  associated `N²`-qubit Ising spin-glass energy form (`σ = 2 z - 1`) and Hermitian diagonal
  Hamiltonian acting on `QubitTSPSpace N` (`70060.tex:102`).
* `Papers.«arxiv-2102.13298».partialChainMatrix`: an explicit invalid binary configuration leaving
  one city and one tour slot unassigned, used to analyze the unit-penalty threshold.

## Main results

* `Papers.«arxiv-2102.13298».eval_tspQUBO`, `Papers.«arxiv-2102.13298».eval_tspQUBOUnscaled`,
  `Papers.«arxiv-2102.13298».eval_tspQUBO_permOneHot`: exact agreement with Eq. (1) and exact
  recovery of `tourLength d π` on valid one-hot tour matrices (`70060.tex:93–99, 248` fn 4).
* `Papers.«arxiv-2102.13298».tspQUBOUnscaled_lt_optTourLength_linearDist`: formalization-note
  witness showing that for every `N ≥ 3`, unit penalty `lam = 1` in Eq. (1) admits an invalid binary
  configuration with objective value `N < 2(N - 1) = optTourLength (linearDist N)`.
* `Papers.«arxiv-2102.13298».tspQUBO_minimizer_iff_isOptimalTour`,
  `Papers.«arxiv-2102.13298».minEigenval_tspIsingHamiltonian`,
  `Papers.«arxiv-2102.13298».tspIsingHamiltonian_groundState_iff`,
  `Papers.«arxiv-2102.13298».minEigenval_tspIsingHamiltonian_signed`: exact equivalence between TSP
  minimization, penalized QUBO minimization, and finding the ground state / ground energy of the
  `N²`-qubit Ising Hamiltonian (`70060.tex:94–102`).
* `Papers.«arxiv-2102.13298».degree_tspIsing_couplingGraph`,
  `Papers.«arxiv-2102.13298».card_edgeFinset_tspIsing_couplingGraph`,
  `Papers.«arxiv-2102.13298».linearDist_tspIsing_nonvacuity`: every qubit in the TSP Ising
  Hamiltonian is coupled to exactly `4(N - 1)` other qubits, yielding `2 N² (N - 1)` undirected
  qubit-qubit couplings for all `N ≥ 3` (`70060.tex:104`, Fig. 1).
-/

public section

open PaperLib PaperLib.Optimization
open scoped BigOperators Matrix

namespace Papers.arxiv_2102_13298

/-! ### 1. TSP QUBO objective (Eq. 1) and one-hot valid-tour correspondence -/

/-- The pure tour-distance QUBO term `∑_{i,j,α} d_{i,j} z_{i,α} z_{j,α+1}` on variables
`(i, α) : Fin N × Fin N`, where `i` is the city index and `α` is the tour position
(`70060.tex:91–96`). -/
def tspTourQUBO {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) :
    QUBO (Fin N × Fin N) ℝ where
  quad := Matrix.of fun u v ↦ if v.2 = nextPos u.2 then d u.1 v.1 else 0
  lin := 0
  const := 0

/-- Evaluating `tspTourQUBO d` on `z_{i,α}` reproduces `∑_{i,j,α} d_{i,j} z_{i,α} z_{j,α+1}`
(`70060.tex:93, 96`). -/
theorem eval_tspTourQUBO {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (z : Matrix (Fin N) (Fin N) Bool) :
    (tspTourQUBO d).eval (Function.uncurry z) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ α : Fin N,
        d i j * boolBit (z i α) * boolBit (z j (nextPos α)) := by
  rw [tspTourQUBO, QUBO.eval_mk_zero]
  simp only [Fintype.sum_prod_type, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single (nextPos α)]
  · simp; rfl
  · intro β _ hβ; simp [hβ]
  · intro h; exact absurd (Finset.mem_univ (nextPos α)) h

/-- On the one-hot binary matrix `permOneHot π` of any valid tour `π`, the QUBO distance sum equals
the closed tour length `tourLength d π` (`70060.tex:93, 248` fn 4). -/
@[simp]
theorem eval_tspTourQUBO_permOneHot {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (π : Equiv.Perm (Fin N)) :
    (tspTourQUBO d).eval (Function.uncurry (permOneHot π)) = tourLength d π := by
  rw [eval_tspTourQUBO, tourLength_eq_sum]
  have hswap :
      ∑ i : Fin N, ∑ j : Fin N, ∑ α : Fin N,
          d i j * boolBit (permOneHot π i α) * boolBit (permOneHot π j (nextPos α)) =
        ∑ α : Fin N, ∑ i : Fin N, ∑ j : Fin N,
          d i j * boolBit (permOneHot π i α) * boolBit (permOneHot π j (nextPos α)) := by
    trans ∑ i : Fin N, ∑ α : Fin N, ∑ j : Fin N,
        d i j * boolBit (permOneHot π i α) * boolBit (permOneHot π j (nextPos α))
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single (π α)]
  · rw [Finset.sum_eq_single (π (nextPos α))]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The penalized TSP QUBO objective (`70060.tex:94–100`, `\label{eq:qubohamiltonianzvar}`):
`∑_{i,j,α} d_{i,j} z_{i,α} z_{j,α+1} + lam * (∑_α (∑_i z_{i,α} - 1)^2 + ∑_i (∑_α z_{i,α} - 1)^2)`.
-/
def tspQUBO {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) :
    QUBO (Fin N × Fin N) ℝ :=
  tspTourQUBO d + lam • assignmentPenaltyQUBO (Fin N)

/-- The unscaled unit-penalty TSP QUBO objective (`lam = 1`), matching the literal display Eq. (1)
(`\label{eq:qubohamiltonianzvar}`, `70060.tex:94–99`). -/
def tspQUBOUnscaled {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) :
    QUBO (Fin N × Fin N) ℝ :=
  tspQUBO d 1

/-- Explicit algebraic formula for `tspQUBO d lam` matching Eq. (1) with penalty coefficient `lam`
(`70060.tex:94–100`). -/
theorem eval_tspQUBO {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (z : Matrix (Fin N) (Fin N) Bool) :
    (tspQUBO d lam).eval (Function.uncurry z) =
      (∑ i : Fin N, ∑ j : Fin N, ∑ α : Fin N,
          d i j * boolBit (z i α) * boolBit (z j (nextPos α))) +
        lam * ((∑ α : Fin N, ((∑ i : Fin N, (boolBit (z i α) : ℝ)) - 1) ^ 2) +
          ∑ i : Fin N, ((∑ α : Fin N, (boolBit (z i α) : ℝ)) - 1) ^ 2) := by
  rw [tspQUBO, QUBO.eval_add, QUBO.eval_smul, eval_tspTourQUBO, eval_assignmentPenaltyQUBO,
    assignmentPenalty_eq_col_add_row]

/-- Explicit algebraic formula for `tspQUBOUnscaled d` matching literal Eq. (1)
(`\label{eq:qubohamiltonianzvar}`, `70060.tex:94–99`). -/
theorem eval_tspQUBOUnscaled {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (z : Matrix (Fin N) (Fin N) Bool) :
    (tspQUBOUnscaled d).eval (Function.uncurry z) =
      (∑ i : Fin N, ∑ j : Fin N, ∑ α : Fin N,
          d i j * boolBit (z i α) * boolBit (z j (nextPos α))) +
        (∑ α : Fin N, ((∑ i : Fin N, (boolBit (z i α) : ℝ)) - 1) ^ 2) +
        ∑ i : Fin N, ((∑ α : Fin N, (boolBit (z i α) : ℝ)) - 1) ^ 2 := by
  rw [tspQUBOUnscaled, eval_tspQUBO, one_mul, add_assoc]

/-- On every valid tour `π`, the penalized TSP QUBO equals `tourLength d π` regardless of `lam`. -/
@[simp]
theorem eval_tspQUBO_permOneHot {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (π : Equiv.Perm (Fin N)) :
    (tspQUBO d lam).eval (Function.uncurry (permOneHot π)) = tourLength d π := by
  simp [tspQUBO]

/-! ### 2. Unit-penalty threshold counterexample (`70060.tex:94–100`) -/

/-- Invalid binary matrix on `Fin N` assigning city `k` to slot `k` for `0 ≤ k < N - 1` while
leaving slot `N - 1` and city `N - 1` completely unassigned. -/
def partialChainMatrix (N : ℕ) : Matrix (Fin N) (Fin N) Bool :=
  Matrix.of fun i α ↦ decide (i = α ∧ α.val < N - 1)

/-- **Unit-penalty discrepancy witness for Eq. (1)** (`70060.tex:94–100`): for every `N ≥ 3`, on the
linear-layout TSP `linearDist N`, the invalid configuration `partialChainMatrix N` achieves
unscaled Eq. (1) objective value `N`, strictly below the optimal valid tour length `2(N - 1)`,
demonstrating that a penalty multiplier `lam > optTourLength d / 2` (discussed at `70060.tex:100`)
is mathematically required for unconstrained global equivalence. -/
theorem tspQUBOUnscaled_lt_optTourLength_linearDist {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    ¬IsAssignmentMatrix (partialChainMatrix N) ∧
      (tspQUBOUnscaled (linearDist N)).eval (Function.uncurry (partialChainMatrix N)) = (N : ℝ) ∧
      (tspQUBOUnscaled (linearDist N)).eval (Function.uncurry (partialChainMatrix N)) <
        optTourLength (linearDist N) := by
  let last : Fin N := ⟨N - 1, by omega⟩
  have hcol_sum : ∀ α : Fin N,
      ∑ i : Fin N, (boolBit (partialChainMatrix N i α) : ℝ) =
        if α.val < N - 1 then 1 else 0 := by
    intro α
    by_cases hα : α.val < N - 1
    · simp only [hα, ↓reduceIte]
      rw [Finset.sum_eq_single α]
      · simp [partialChainMatrix, hα]
      · intro i _ hi; simp [partialChainMatrix, hi]
      · intro h; exact absurd (Finset.mem_univ α) h
    · simp only [hα, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ by simp [partialChainMatrix, hα]
  have hrow_sum : ∀ i : Fin N,
      ∑ α : Fin N, (boolBit (partialChainMatrix N i α) : ℝ) =
        if i.val < N - 1 then 1 else 0 := by
    intro i
    by_cases hi : i.val < N - 1
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp [partialChainMatrix, hi]
      · intro α _ hα; simp [partialChainMatrix, hα.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      by_cases hia : i = α
      · subst hia; simp [partialChainMatrix, hi]
      · simp [partialChainMatrix, hia]
  have hpen : assignmentPenalty (partialChainMatrix N) = 2 := by
    have hsum1 : ∑ x : Fin N, ((if x.val < N - 1 then (1 : ℝ) else 0) - 1) ^ 2 = 1 := by
      rw [Finset.sum_eq_single last]
      · simp [last]
      · intro x _ hx
        have hlt : x.val < N - 1 := by
          have := x.isLt
          have hne : x.val ≠ N - 1 := fun hv ↦ hx (Fin.ext hv)
          omega
        simp [hlt]
      · intro h; exact absurd (Finset.mem_univ last) h
    rw [assignmentPenalty_eq_col_add_row]
    simp_rw [hcol_sum, hrow_sum]
    rw [hsum1]
    norm_num
  have hnot : ¬IsAssignmentMatrix (partialChainMatrix N) := fun ha ↦ by
    have h0 := (assignmentPenalty_eq_zero_iff (partialChainMatrix N)).mpr ha
    linarith
  have htour : (tspTourQUBO (linearDist N)).eval (Function.uncurry (partialChainMatrix N)) =
      (N : ℝ) - 2 := by
    rw [eval_tspTourQUBO]
    have hswap :
        ∑ i : Fin N, ∑ j : Fin N, ∑ α : Fin N,
            linearDist N i j * boolBit (partialChainMatrix N i α) *
              boolBit (partialChainMatrix N j (nextPos α)) =
          ∑ α : Fin N, ∑ i : Fin N, ∑ j : Fin N,
            linearDist N i j * boolBit (partialChainMatrix N i α) *
              boolBit (partialChainMatrix N j (nextPos α)) := by
      trans ∑ i : Fin N, ∑ α : Fin N, ∑ j : Fin N,
          linearDist N i j * boolBit (partialChainMatrix N i α) *
            boolBit (partialChainMatrix N j (nextPos α))
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ α : Fin N,
        (∑ i : Fin N, ∑ j : Fin N,
            linearDist N i j * boolBit (partialChainMatrix N i α) *
              boolBit (partialChainMatrix N j (nextPos α))) =
          if α.val < N - 2 then 1 else 0 := by
      intro α
      by_cases hα : α.val < N - 2
      · have hα1 : α.val < N - 1 := by omega
        have hnlt : α.val + 1 < N := by omega
        have hnext : (nextPos α).val = α.val + 1 := val_nextPos_of_lt hnlt
        have hn1 : (nextPos α).val < N - 1 := by omega
        have hpa : partialChainMatrix N α α = true := by simp [partialChainMatrix, hα1]
        have hpn : partialChainMatrix N (nextPos α) (nextPos α) = true := by
          simp [partialChainMatrix, hn1]
        simp only [hα, ↓reduceIte]
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single (nextPos α)]
          · rw [hpa, hpn, boolBit_true, mul_one, mul_one, linearDist_apply, hnext,
              Nat.cast_add, Nat.cast_one, show (α.val : ℝ) - ((α.val : ℝ) + 1) = -1 by ring,
              abs_neg, abs_one]
          · intro j _ hj; simp [partialChainMatrix, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ ↦ by simp [partialChainMatrix, hi]
        · intro h; exact absurd (Finset.mem_univ α) h
      · simp only [hα, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hα1 : α.val < N - 1
        · have hnext : (nextPos α).val = N - 1 := by
            rw [val_nextPos_of_lt (by omega : α.val + 1 < N)]; omega
          have hnnot : ¬(nextPos α).val < N - 1 := by omega
          simp [partialChainMatrix, hnnot]
        · simp [partialChainMatrix, hα1]
    simp_rw [hterm]
    let stepFn : ℕ → ℝ := fun k ↦ if k < N - 2 then 1 else 0
    change ∑ α : Fin N, stepFn α.val = (N : ℝ) - 2
    rw [Fin.sum_univ_eq_sum_range stepFn]
    have hrange : ∑ k ∈ Finset.range N, stepFn k = ∑ k ∈ Finset.range ((N - 2) + 2), stepFn k := by
      rw [show (N - 2) + 2 = N by omega]
    rw [hrange, Finset.sum_range_add]
    have hfirst : ∑ x ∈ Finset.range (N - 2), stepFn x = ((N - 2 : ℕ) : ℝ) := by
      calc
        ∑ x ∈ Finset.range (N - 2), stepFn x = ∑ _x ∈ Finset.range (N - 2), (1 : ℝ) :=
          Finset.sum_congr rfl fun x hx ↦ by simp [stepFn, Finset.mem_range.mp hx]
        _ = ((N - 2 : ℕ) : ℝ) := by simp
    have hsecond : ∑ x ∈ Finset.range 2, stepFn (N - 2 + x) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have hnotlt : ¬N - 2 + x < N - 2 := by omega
        simp [stepFn, hnotlt]
    rw [hfirst, hsecond, add_zero, Nat.cast_sub (by omega), Nat.cast_ofNat]
  have heval :
      (tspQUBOUnscaled (linearDist N)).eval (Function.uncurry (partialChainMatrix N)) =
        (N : ℝ) := by
    rw [tspQUBOUnscaled, tspQUBO, QUBO.eval_add, QUBO.eval_smul, one_mul, htour,
      eval_assignmentPenaltyQUBO, hpen]
    ring
  refine ⟨hnot, heval, ?_⟩
  rw [heval, optTourLength_linearDist]
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-! ### 3. Exact QUBO and `N²`-qubit Ising Hamiltonian equivalence (`70060.tex:94–102`) -/

/-- The `N²`-qubit Ising spin-glass form obtained from `tspQUBO d lam` via `σ_{i,α} = 2 z_{i,α} - 1`
(`70060.tex:102`). -/
noncomputable def tspIsing {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) :
    IsingForm (Fin N × Fin N) ℝ :=
  (tspQUBO d lam).toIsing

/-- The `N²`-qubit diagonal quantum Ising Hamiltonian acting on `QubitTSPSpace N`
(`70060.tex:102`). -/
noncomputable def tspIsingHamiltonian {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) : Matrix (Fin N × Fin N → Bool) (Fin N × Fin N → Bool) ℂ :=
  (tspIsing d lam).hamiltonian

/-- `tspIsingHamiltonian d lam` is Hermitian. -/
theorem isHermitian_tspIsingHamiltonian {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) : (tspIsingHamiltonian d lam).IsHermitian :=
  (tspIsing d lam).isHermitian_hamiltonian

private lemma minEigenval_congr_mat {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {A B : Matrix X X ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    PaperLib.Matrix.IsHermitian.minEigenval hA = PaperLib.Matrix.IsHermitian.minEigenval hB := by
  subst h; rfl

private lemma rayleighQuot_congr_mat {X : Type*} [Fintype X] [DecidableEq X]
    {A B : Matrix X X ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ψ : EuclideanSpace ℂ X) :
    PaperLib.Matrix.IsHermitian.rayleighQuot hA ψ =
      PaperLib.Matrix.IsHermitian.rayleighQuot hB ψ := by
  subst h; rfl

/-- **General exact QUBO equivalence** (allowing arbitrary signed distances bounded below by `-M`,
`M ≥ 0`): whenever `optTourLength d + N³ M < 2 lam`, a binary matrix `z` globally minimizes
`tspQUBO d lam` if and only if `z = permOneHot π` for a globally optimal TSP tour `π`. -/
theorem tspQUBO_minimizer_iff_isOptimalTour_of_lowerBound {N : ℕ} [NeZero N]
    {d : Matrix (Fin N) (Fin N) ℝ} {M lam : ℝ} (hM : 0 ≤ M) (hd : ∀ i j, -M ≤ d i j)
    (hlam : optTourLength d + (N : ℝ) ^ 3 * M < 2 * lam) (z : Matrix (Fin N) (Fin N) Bool) :
    (∀ z' : Matrix (Fin N) (Fin N) Bool,
        (tspQUBO d lam).eval (Function.uncurry z) ≤
          (tspQUBO d lam).eval (Function.uncurry z')) ↔
      ∃ π : Equiv.Perm (Fin N), z = permOneHot π ∧ IsOptimalTour d π := by
  obtain ⟨π₀, hπ₀⟩ := exists_isOptimalTour d
  let f : Matrix (Fin N) (Fin N) Bool → ℝ := fun w ↦ (tspTourQUBO d).eval (Function.uncurry w)
  let g : Matrix (Fin N) (Fin N) Bool → ℝ := assignmentPenalty
  have hfg : ∀ w : Matrix (Fin N) (Fin N) Bool,
      (tspQUBO d lam).eval (Function.uncurry w) = f w + lam * g w := fun w ↦ by
    rw [tspQUBO, QUBO.eval_add, QUBO.eval_smul, eval_assignmentPenaltyQUBO w]
  have hlow : ∀ w, g w ≠ 0 → -((N : ℝ) ^ 3 * M) ≤ f w := by
    intro w _
    simp only [f, eval_tspTourQUBO]
    have hterm : ∀ i j α : Fin N,
        -M ≤ d i j * boolBit (w i α) * boolBit (w j (nextPos α)) := by
      intro i j α
      cases w i α <;> cases w j (nextPos α) <;> simp [hM, hd i j]
    calc
      -((N : ℝ) ^ 3 * M) = ∑ _i : Fin N, ∑ _j : Fin N, ∑ _α : Fin N, (-M) := by
        simp [pow_succ]; ring
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, ∑ α : Fin N,
            d i j * boolBit (w i α) * boolBit (w j (nextPos α)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun α _ ↦
          hterm i j α
  have hgap : ∀ w, g w ≠ 0 → 2 ≤ g w := fun w hw ↦
    two_le_assignmentPenalty_of_not fun ha ↦ hw ((assignmentPenalty_eq_zero_iff w).mpr ha)
  have hf₀ : f (permOneHot π₀) = optTourLength d := by
    simp [f, hπ₀.tourLength_eq]
  have hlam0 : 0 ≤ lam := by
    have hopt_low : -((N : ℝ) ^ 3 * M) ≤ optTourLength d := by
      rw [← hπ₀.tourLength_eq, ← eval_tspTourQUBO_permOneHot]
      simp only [eval_tspTourQUBO]
      calc
        -((N : ℝ) ^ 3 * M) = ∑ _i : Fin N, ∑ _j : Fin N, ∑ _α : Fin N, (-M) := by
          simp [pow_succ]; ring
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum fun α _ ↦ by
            cases permOneHot π₀ i α <;> cases permOneHot π₀ j (nextPos α) <;> simp [hM, hd i j]
    linarith
  have hthresh : f (permOneHot π₀) - -((N : ℝ) ^ 3 * M) < lam * 2 := by
    rw [hf₀]; linarith
  have hpen_iff :=
    penalty_minimizer_iff (assignmentPenalty_permOneHot π₀) hgap hlow hlam0 hthresh z
  have hlhs :
      (∀ z' : Matrix (Fin N) (Fin N) Bool,
          (tspQUBO d lam).eval (Function.uncurry z) ≤
            (tspQUBO d lam).eval (Function.uncurry z')) ↔
        ∀ z' : Matrix (Fin N) (Fin N) Bool, f z + lam * g z ≤ f z' + lam * g z' :=
    forall_congr' fun z' ↦ by rw [hfg z, hfg z']
  rw [hlhs, hpen_iff]
  constructor
  · rintro ⟨hgz, hmin⟩
    obtain ⟨π, rfl, _⟩ :=
      (isAssignmentMatrix_iff_existsUnique_perm z).mp ((assignmentPenalty_eq_zero_iff z).mp hgz)
    refine ⟨π, rfl, (isOptimalTour_iff_forall_le d π).mpr fun π' ↦ ?_⟩
    simpa [f] using hmin (permOneHot π') (assignmentPenalty_permOneHot π')
  · rintro ⟨π, rfl, hopt⟩
    refine ⟨assignmentPenalty_permOneHot π, fun w hgw ↦ ?_⟩
    obtain ⟨π', rfl, _⟩ :=
      (isAssignmentMatrix_iff_existsUnique_perm w).mp ((assignmentPenalty_eq_zero_iff w).mp hgw)
    simpa [f] using (isOptimalTour_iff_forall_le d π).mp hopt π'

/-- **Exact QUBO equivalence for nonnegative TSP distances** (`70060.tex:94–100`): whenever
`d_{i,j} ≥ 0` and `optTourLength d < 2 lam`, global minimizers of `tspQUBO d lam` are precisely the
one-hot matrices of optimal TSP tours. -/
theorem tspQUBO_minimizer_iff_isOptimalTour {N : ℕ} [NeZero N] {d : Matrix (Fin N) (Fin N) ℝ}
    {lam : ℝ} (hd : ∀ i j, 0 ≤ d i j) (hlam : optTourLength d < 2 * lam)
    (z : Matrix (Fin N) (Fin N) Bool) :
    (∀ z' : Matrix (Fin N) (Fin N) Bool,
        (tspQUBO d lam).eval (Function.uncurry z) ≤
          (tspQUBO d lam).eval (Function.uncurry z')) ↔
      ∃ π : Equiv.Perm (Fin N), z = permOneHot π ∧ IsOptimalTour d π :=
  tspQUBO_minimizer_iff_isOptimalTour_of_lowerBound le_rfl (fun i j ↦ by simpa using hd i j)
    (by simpa using hlam) z

/-- **Ising ground energy for arbitrary signed distances** (`70060.tex:102`): whenever
`d_{i,j} ≥ -M` (`M ≥ 0`) and `optTourLength d + N³ M < 2 lam`, the ground energy (minimum
eigenvalue) of the `N²`-qubit Ising Hamiltonian `tspIsingHamiltonian d lam` equals
`optTourLength d`. -/
theorem minEigenval_tspIsingHamiltonian_signed {N : ℕ} [NeZero N] {d : Matrix (Fin N) (Fin N) ℝ}
    {M lam : ℝ} (hM : 0 ≤ M) (hd : ∀ i j, -M ≤ d i j)
    (hlam : optTourLength d + (N : ℝ) ^ 3 * M < 2 * lam) :
    PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_tspIsingHamiltonian d lam) =
      optTourLength d := by
  have hmat : tspIsingHamiltonian d lam = diagHamiltonian (tspQUBO d lam).toIsing.eval := by
    rw [tspIsingHamiltonian, tspIsing, IsingForm.hamiltonian_eq_diagHamiltonian]
  rw [minEigenval_congr_mat hmat _ (isHermitian_diagHamiltonian (tspQUBO d lam).toIsing.eval),
    minEigenval_ising_eq_inf_qubo]
  obtain ⟨π₀, hπ₀⟩ := exists_isOptimalTour d
  have hmin : ∀ z' : Matrix (Fin N) (Fin N) Bool,
      (tspQUBO d lam).eval (Function.uncurry (permOneHot π₀)) ≤
        (tspQUBO d lam).eval (Function.uncurry z') :=
    (tspQUBO_minimizer_iff_isOptimalTour_of_lowerBound hM hd hlam (permOneHot π₀)).mpr
      ⟨π₀, rfl, hπ₀⟩
  apply le_antisymm
  · refine le_trans (Finset.inf'_le _ (Finset.mem_univ (Function.uncurry (permOneHot π₀)))) ?_
    rw [eval_tspQUBO_permOneHot, hπ₀.tourLength_eq]
  · refine Finset.le_inf' _ _ fun u _ ↦ ?_
    have hu : u = Function.uncurry (Matrix.of (Function.curry u)) := by ext ⟨i, α⟩; rfl
    rw [hu, ← hπ₀.tourLength_eq, ← eval_tspQUBO_permOneHot d lam π₀]
    exact hmin (Matrix.of (Function.curry u))

/-- **Ising ground energy equals optimal TSP tour length** (`70060.tex:102`): for nonnegative
distances `d_{i,j} ≥ 0` and penalty `optTourLength d < 2 lam`, the ground energy of
`tspIsingHamiltonian d lam` equals `optTourLength d`. -/
theorem minEigenval_tspIsingHamiltonian {N : ℕ} [NeZero N] {d : Matrix (Fin N) (Fin N) ℝ}
    {lam : ℝ} (hd : ∀ i j, 0 ≤ d i j) (hlam : optTourLength d < 2 * lam) :
    PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_tspIsingHamiltonian d lam) =
      optTourLength d :=
  minEigenval_tspIsingHamiltonian_signed le_rfl (fun i j ↦ by simpa using hd i j)
    (by simpa using hlam)

/-- **Ising ground-state characterization** (`70060.tex:102`): for nonnegative `d` and
`optTourLength d < 2 lam`, a nonzero `N²`-qubit state `ψ : QubitTSPSpace N` attains the ground
energy of `tspIsingHamiltonian d lam` if and only if every computational basis configuration in the
support of `ψ` is the one-hot encoding of an optimal TSP tour. -/
theorem tspIsingHamiltonian_groundState_iff {N : ℕ} [NeZero N] {d : Matrix (Fin N) (Fin N) ℝ}
    {lam : ℝ} (hd : ∀ i j, 0 ≤ d i j) (hlam : optTourLength d < 2 * lam)
    {ψ : QubitTSPSpace N} (hψ : ψ ≠ 0) :
    PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_tspIsingHamiltonian d lam) ψ =
        PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_tspIsingHamiltonian d lam) ↔
      ∀ u : Fin N × Fin N → Bool, ψ.ofLp u ≠ 0 →
        ∃ π : Equiv.Perm (Fin N), u = Function.uncurry (permOneHot π) ∧ IsOptimalTour d π := by
  have hmat : tspIsingHamiltonian d lam = diagHamiltonian (tspIsing d lam).eval :=
    (tspIsing d lam).hamiltonian_eq_diagHamiltonian
  have hmin_eq := minEigenval_congr_mat hmat (isHermitian_tspIsingHamiltonian d lam)
    (isHermitian_diagHamiltonian (tspIsing d lam).eval)
  have hray_eq := rayleighQuot_congr_mat hmat (isHermitian_tspIsingHamiltonian d lam)
    (isHermitian_diagHamiltonian (tspIsing d lam).eval) ψ
  have hinf : Finset.univ.inf' Finset.univ_nonempty (tspIsing d lam).eval = optTourLength d := by
    rw [← minEigenval_diagHamiltonian, ← hmin_eq]
    exact minEigenval_tspIsingHamiltonian hd hlam
  rw [hray_eq, hmin_eq, rayleighQuot_diagHamiltonian_eq_minEigenval_iff (tspIsing d lam).eval hψ]
  refine forall_congr' fun u ↦ imp_congr_right fun _ ↦ ?_
  rw [hinf, tspIsing, QUBO.eval_toIsing]
  let z : Matrix (Fin N) (Fin N) Bool := Matrix.of (Function.curry u)
  have hu : u = Function.uncurry z := by ext ⟨i, α⟩; rfl
  constructor
  · intro heq
    have hglob : ∀ z' : Matrix (Fin N) (Fin N) Bool,
        (tspQUBO d lam).eval (Function.uncurry z) ≤
          (tspQUBO d lam).eval (Function.uncurry z') := by
      intro z'
      have hle := Finset.inf'_le (tspIsing d lam).eval (Finset.mem_univ (Function.uncurry z'))
      rw [hinf, tspIsing, QUBO.eval_toIsing] at hle
      rw [← hu, heq]
      exact hle
    obtain ⟨π, hzπ, hopt⟩ := (tspQUBO_minimizer_iff_isOptimalTour hd hlam z).mp hglob
    exact ⟨π, hu.trans (congr_arg Function.uncurry hzπ), hopt⟩
  · rintro ⟨π, rfl, hopt⟩
    rw [eval_tspQUBO_permOneHot, hopt.tourLength_eq]

/-! ### 4. Exact qubit-qubit coupling count `4(N - 1)` and `2 N² (N - 1)` (`70060.tex:104`) -/

/-- Exact characterization of qubit-qubit adjacency in `(tspIsing d lam).couplingGraph` for `N ≥ 3`
cities with zero diagonal `d_{i,i} = 0`, nonzero inter-city distances `d_{i,j} ≠ 0` (`i ≠ j`), and
nonzero constraint penalty `lam ≠ 0` (`70060.tex:104`, Fig. 1). -/
theorem tspIsing_couplingGraph_adj {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {d : Matrix (Fin N) (Fin N) ℝ} {lam : ℝ} (hdiag : ∀ i, d i i = 0)
    (hoff : ∀ i j, i ≠ j → d i j ≠ 0) (hlam : lam ≠ 0) (u v : Fin N × Fin N) :
    (tspIsing d lam).couplingGraph.Adj u v ↔
      (u.2 = v.2 ∧ u.1 ≠ v.1) ∨
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (v.2 = nextPos u.2 ∧ u.1 ≠ v.1) ∨
      (v.2 = prevPos u.2 ∧ u.1 ≠ v.1) := by
  have hN2 : 2 ≤ N := by omega
  have hprev_iff : u.2 = nextPos v.2 ↔ v.2 = prevPos u.2 :=
    ⟨fun h ↦ by rw [h, prevPos_nextPos], fun h ↦ by rw [h, nextPos_prevPos]⟩
  rw [tspIsing, QUBO.couplingGraph_toIsing, QUBO.couplingGraph_adj]
  simp only [tspQUBO, QUBO.add_quad, QUBO.smul_quad, tspTourQUBO,
    Matrix.add_apply, Matrix.smul_apply, assignmentPenaltyQUBO_quad_apply, Matrix.of_apply,
    smul_eq_mul, hprev_iff]
  rcases u with ⟨i, α⟩
  rcases v with ⟨j, β⟩
  dsimp only
  by_cases hα : α = β
  · subst hα
    have hn1 : α ≠ nextPos α := (nextPos_ne_self hN2 α).symm
    have hn2 : α ≠ prevPos α := (prevPos_ne_self hN2 α).symm
    by_cases hi : i = j
    · subst hi; simp
    · have hij : (i, α) ≠ (j, α) := fun h ↦ hi (congr_arg Prod.fst h)
      have hji : j ≠ i := Ne.symm hi
      have hlhs : ((if α = nextPos α then d i j else 0) +
          lam * ((if α = α ∧ i ≠ j then 1 else 0) + (if i = j ∧ α ≠ α then 1 else 0)) +
          ((if α = prevPos α then d j i else 0) +
            lam * ((if α = α ∧ j ≠ i then 1 else 0) + (if j = i ∧ α ≠ α then 1 else 0)))) =
          2 * lam := by
        simp [hn1, hn2, hi, hji]; ring
      rw [hlhs]
      exact ⟨fun _ ↦ Or.inl ⟨rfl, hi⟩, fun _ ↦ ⟨hij, mul_ne_zero two_ne_zero hlam⟩⟩
  · have hβα : β ≠ α := Ne.symm hα
    by_cases hi : i = j
    · subst hi
      have hij : (i, α) ≠ (i, β) := fun h ↦ hα (congr_arg Prod.snd h)
      have hlhs : ((if β = nextPos α then d i i else 0) +
          lam * ((if α = β ∧ i ≠ i then 1 else 0) + (if i = i ∧ α ≠ β then 1 else 0)) +
          ((if β = prevPos α then d i i else 0) +
            lam * ((if β = α ∧ i ≠ i then 1 else 0) + (if i = i ∧ β ≠ α then 1 else 0)))) =
          2 * lam := by
        simp [hdiag i, hα, hβα]; ring
      rw [hlhs]
      exact ⟨fun _ ↦ Or.inr (Or.inl ⟨rfl, hα⟩), fun _ ↦ ⟨hij, mul_ne_zero two_ne_zero hlam⟩⟩
    · have hij : (i, α) ≠ (j, β) := fun h ↦ hi (congr_arg Prod.fst h)
      have hji : j ≠ i := Ne.symm hi
      have hlhs : ((if β = nextPos α then d i j else 0) +
          lam * ((if α = β ∧ i ≠ j then 1 else 0) + (if i = j ∧ α ≠ β then 1 else 0)) +
          ((if β = prevPos α then d j i else 0) +
            lam * ((if β = α ∧ j ≠ i then 1 else 0) + (if j = i ∧ β ≠ α then 1 else 0)))) =
          (if β = nextPos α then d i j else 0) + (if β = prevPos α then d j i else 0) := by
        simp [hα, hβα, hi, hji]
      rw [hlhs]
      by_cases hn1 : β = nextPos α
      · subst hn1
        have hn2 : nextPos α ≠ prevPos α := nextPos_ne_prevPos hN α
        simp only [↓reduceIte, hn2, add_zero]
        exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl ⟨trivial, hi⟩)), fun _ ↦ ⟨hij, hoff i j hi⟩⟩
      · by_cases hn2 : β = prevPos α
        · subst hn2
          simp only [hn1, ↓reduceIte, zero_add]
          exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr ⟨trivial, hi⟩)), fun _ ↦ ⟨hij, hoff j i hji⟩⟩
        · simp [hij, hα, hi, hn1, hn2]

/-- **Per-qubit coupling degree `4(N - 1)`** (`70060.tex:104`): for every `N ≥ 3`, nonzero penalty
`lam ≠ 0`, zero self-distances `d_{i,i} = 0`, and nonzero inter-city distances `d_{i,j} ≠ 0`
(`i ≠ j`), each of the `N²` qubits in `(tspIsing d lam).couplingGraph` is coupled to exactly
`4(N - 1)` other qubits. -/
theorem degree_tspIsing_couplingGraph {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {d : Matrix (Fin N) (Fin N) ℝ} {lam : ℝ} (hdiag : ∀ i, d i i = 0)
    (hoff : ∀ i j, i ≠ j → d i j ≠ 0) (hlam : lam ≠ 0) (u : Fin N × Fin N)
    [DecidableRel (tspIsing d lam).couplingGraph.Adj] :
    (tspIsing d lam).couplingGraph.degree u = 4 * (N - 1) := by
  have hN2 : 2 ≤ N := by omega
  let s₁ : Finset (Fin N × Fin N) := (Finset.univ.erase u.1) ×ˢ {u.2}
  let s₂ : Finset (Fin N × Fin N) := ({u.1} : Finset (Fin N)) ×ˢ (Finset.univ.erase u.2)
  let s₃ : Finset (Fin N × Fin N) := (Finset.univ.erase u.1) ×ˢ {nextPos u.2}
  let s₄ : Finset (Fin N × Fin N) := (Finset.univ.erase u.1) ×ˢ {prevPos u.2}
  have hmem₁ : ∀ v, v ∈ s₁ ↔ u.2 = v.2 ∧ u.1 ≠ v.1 := fun ⟨j, β⟩ ↦ by
    simp only [s₁, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩⟩
  have hmem₂ : ∀ v, v ∈ s₂ ↔ u.1 = v.1 ∧ u.2 ≠ v.2 := fun ⟨j, β⟩ ↦ by
    simp only [s₂, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ,
      and_true]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  have hmem₃ : ∀ v, v ∈ s₃ ↔ v.2 = nextPos u.2 ∧ u.1 ≠ v.1 := fun ⟨j, β⟩ ↦ by
    simp only [s₃, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1⟩⟩
  have hmem₄ : ∀ v, v ∈ s₄ ↔ v.2 = prevPos u.2 ∧ u.1 ≠ v.1 := fun ⟨j, β⟩ ↦ by
    simp only [s₄, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1⟩⟩
  have hd12 : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun v h1 h2 ↦
    ((hmem₁ v).mp h1).2 ((hmem₂ v).mp h2).1
  have hd13 : Disjoint s₁ s₃ := Finset.disjoint_left.mpr fun v h1 h3 ↦
    nextPos_ne_self hN2 u.2 (((hmem₃ v).mp h3).1.symm.trans ((hmem₁ v).mp h1).1.symm)
  have hd14 : Disjoint s₁ s₄ := Finset.disjoint_left.mpr fun v h1 h4 ↦
    prevPos_ne_self hN2 u.2 (((hmem₄ v).mp h4).1.symm.trans ((hmem₁ v).mp h1).1.symm)
  have hd23 : Disjoint s₂ s₃ := Finset.disjoint_left.mpr fun v h2 h3 ↦
    ((hmem₃ v).mp h3).2 ((hmem₂ v).mp h2).1
  have hd24 : Disjoint s₂ s₄ := Finset.disjoint_left.mpr fun v h2 h4 ↦
    ((hmem₄ v).mp h4).2 ((hmem₂ v).mp h2).1
  have hd34 : Disjoint s₃ s₄ := Finset.disjoint_left.mpr fun v h3 h4 ↦
    nextPos_ne_prevPos hN u.2 (((hmem₃ v).mp h3).1.symm.trans ((hmem₄ v).mp h4).1)
  have hnbhd : (tspIsing d lam).couplingGraph.neighborFinset u = (s₁ ∪ s₂) ∪ (s₃ ∪ s₄) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, tspIsing_couplingGraph_adj hN hdiag hoff hlam,
      Finset.mem_union, Finset.mem_union, Finset.mem_union, hmem₁, hmem₂, hmem₃, hmem₄, or_assoc]
  have hc1 : s₁.card = N - 1 := by simp [s₁, Finset.card_erase_of_mem]
  have hc2 : s₂.card = N - 1 := by simp [s₂, Finset.card_erase_of_mem]
  have hc3 : s₃.card = N - 1 := by simp [s₃, Finset.card_erase_of_mem]
  have hc4 : s₄.card = N - 1 := by simp [s₄, Finset.card_erase_of_mem]
  rw [SimpleGraph.degree, hnbhd,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hd13, hd14⟩,
       Finset.disjoint_union_right.mpr ⟨hd23, hd24⟩⟩),
    Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd34, hc1, hc2, hc3, hc4]
  omega

/-- **Total qubit-qubit coupling count `2 N² (N - 1)`** (`70060.tex:104`): under the same complete
inter-city distance conditions (`N ≥ 3`, `d_{i,i} = 0`, `d_{i,j} ≠ 0` for `i ≠ j`, `lam ≠ 0`), the
TSP Ising Hamiltonian requires exactly `2 N² (N - 1)` undirected qubit-qubit couplings. -/
theorem card_edgeFinset_tspIsing_couplingGraph {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {d : Matrix (Fin N) (Fin N) ℝ} {lam : ℝ} (hdiag : ∀ i, d i i = 0)
    (hoff : ∀ i j, i ≠ j → d i j ≠ 0) (hlam : lam ≠ 0)
    [Fintype (tspIsing d lam).couplingGraph.edgeSet] :
    (tspIsing d lam).couplingGraph.edgeFinset.card = 2 * N ^ 2 * (N - 1) := by
  have : DecidableRel (tspIsing d lam).couplingGraph.Adj :=
    Classical.decRel (tspIsing d lam).couplingGraph.Adj
  have hhand := (tspIsing d lam).couplingGraph.sum_degrees_eq_twice_card_edges
  simp only [degree_tspIsing_couplingGraph hN hdiag hoff hlam, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul,
    SimpleGraph.edgeFinset, Set.toFinset_card] at hhand ⊢
  rw [Fintype.card_eq_nat_card] at hhand ⊢
  have hmul : 2 * Nat.card (tspIsing d lam).couplingGraph.edgeSet = 2 * (2 * N ^ 2 * (N - 1)) := by
    rw [← hhand]; ring
  omega

/-- Unconditional joint non-vacuity witness on the `N`-city linear TSP (`N ≥ 3`, including Fig. 1's
`N = 4` benchmark with 16 qubits, degree 12, 96 couplings, and ground energy `6`): `linearDist N`
with penalty `lam = N` simultaneously satisfies exact Ising ground-state equivalence (`ground energy
= 2(N - 1)`), per-qubit degree `4(N - 1)`, and total coupling count `2 N² (N - 1)`. -/
theorem linearDist_tspIsing_nonvacuity {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    let G := (tspIsing (linearDist N) (N : ℝ)).couplingGraph
    PaperLib.Matrix.IsHermitian.minEigenval
        (isHermitian_tspIsingHamiltonian (linearDist N) (N : ℝ)) = 2 * ((N : ℝ) - 1) ∧
      (∀ u : Fin N × Fin N, ∀ [DecidableRel G.Adj], G.degree u = 4 * (N - 1)) ∧
      ∀ [Fintype G.edgeSet], G.edgeFinset.card = 2 * N ^ 2 * (N - 1) := by
  have hlam : optTourLength (linearDist N) < 2 * (N : ℝ) := by
    rw [optTourLength_linearDist]; linarith
  have hlam0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hoff : ∀ i j : Fin N, i ≠ j → linearDist N i j ≠ 0 :=
    fun i j hij ↦ ne_of_gt (linearDist_pos_of_ne hij)
  refine ⟨?_, ?_, ?_⟩
  · rw [minEigenval_tspIsingHamiltonian linearDist_nonneg hlam, optTourLength_linearDist]
  · intro u _
    exact degree_tspIsing_couplingGraph hN linearDist_self hoff hlam0 u
  · intro _
    exact card_edgeFinset_tspIsing_couplingGraph hN linearDist_self hoff hlam0

end Papers.arxiv_2102_13298
