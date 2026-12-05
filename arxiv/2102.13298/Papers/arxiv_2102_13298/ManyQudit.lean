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

public import CslibFrontier.Foundations.Quantum.Measurement
public import PaperLib.Optimization.IntegerProgramming.QUBO
public import Papers.arxiv_2102_13298.Defs
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many-Qudit TSP Hamiltonians, Ring Locality Analysis, and Binary Encoding

Section III (`\label{sec:tspqudits}`, `70060.tex:115–148`) of Vargas-Calderón et al.
(`arXiv:2102.13298`), formalized on `QuditTSPSpace N`, `Cslib.Quantum.ket`,
`TauCeti.QuantumSpin.inclusion`, and `PaperLib.Matrix.IsHermitian.rayleighQuot` under standard Lean
axioms.

## Main definitions

* `Papers.«arxiv-2102.13298».quditDiagEnergy`,
  `Papers.«arxiv-2102.13298».literalQuditHamiltonian`,
  `Papers.«arxiv-2102.13298».diagQuditHamiltonian`: the global many-qudit Hamiltonian of Eq. (2)
  (`\label{eq:hamiltonian}`, `70060.tex:124–132`), both with literal off-diagonal penalty `p`
  (`70060.tex:132`) and with zero off-diagonal entries (sharp diagonal repair).
* `Papers.«arxiv-2102.13298».kroneckerDelta`, `Papers.«arxiv-2102.13298».twoBodyOp`,
  `Papers.«arxiv-2102.13298».twoQuditCylinder`, `Papers.«arxiv-2102.13298».ringHamiltonianOf`,
  `Papers.«arxiv-2102.13298».ringQuditHamiltonian`: the literal two-qudit operator Eq. (3)
  (`\label{eq:twobody}`, `70060.tex:136`), its cylinder embedding bridged to
  `TauCeti.QuantumSpin.inclusion`, and the 1D periodic nearest-neighbour Hamiltonian Eq. (4)
  (`\label{eq:twobodyhamiltonian}`, `70060.tex:141`).
* `Papers.«arxiv-2102.13298».ringCouplingGraph`: the 1D periodic ring interaction graph of Eq. (4)
  (`70060.tex:145`, Fig. 1).
* `Papers.«arxiv-2102.13298».collisionProj`, `Papers.«arxiv-2102.13298».collisionCount`,
  `Papers.«arxiv-2102.13298».pairwiseQuditHamiltonian`: the repaired two-qudit Hamiltonian adding
  diagonal pairwise exclusion penalties `p' δ_{n_k, n_ℓ}` across all `N(N - 1)/2` qudit pairs.
* `Papers.«arxiv-2102.13298».binaryQuditConfigEquiv`,
  `Papers.«arxiv-2102.13298».binaryQuditSpaceEquiv`,
  `Papers.«arxiv-2102.13298».binaryEncodeHamiltonian`: binary HOBO encoding of `2^b` qudits of
  dimension `2^b` into `2^b · b` qubits (`70060.tex:147`).

## Main results

* `Papers.«arxiv-2102.13298».minEigenval_diagQuditHamiltonian`,
  `Papers.«arxiv-2102.13298».diagQuditHamiltonian_groundState_iff`: exact TSP ground energy and
  ground-state characterization of the diagonal Eq. (2) many-qudit Hamiltonian for `optTourLength d
  < p`.
* `Papers.«arxiv-2102.13298».literalQuditHamiltonian_ket_minimizer_iff`,
  `Papers.«arxiv-2102.13298».literalQuditHamiltonian_minEigenval_lt_optTourLength`,
  `Papers.«arxiv-2102.13298».literalQuditHamiltonian_invalid_zero_eigenvector`: computational-basis
  exactness vs. quantum superposition failure caused by the off-diagonal specification `⟨n|H|n'⟩ =
  p` (`70060.tex:132`).
* `Papers.«arxiv-2102.13298».twoQuditCylinder_eq_tauCeti_inclusion`,
  `Papers.«arxiv-2102.13298».ringQuditHamiltonian_validTour_ket_eq`,
  `Papers.«arxiv-2102.13298».ringQuditHamiltonian_validTour_minimizer_iff`,
  `Papers.«arxiv-2102.13298».degree_ringCouplingGraph`,
  `Papers.«arxiv-2102.13298».card_edgeFinset_ringCouplingGraph`: canonical spin-chain inclusion,
  exact valid-tour expectation values, and `N`-coupling / degree-`2` ring sparsity (`70060.tex:141–
  145`).
* `Papers.«arxiv-2102.13298».ringQuditHamiltonian_const_ket_lt_optTourLength`,
  `Papers.«arxiv-2102.13298».ringQuditHamiltonian_minEigenval_lt_optTourLength`,
  `Papers.«arxiv-2102.13298».no_nearestNeighbor_ring_solves_linearTSP_fin4`: refutations of the
  unconstrained ground-state claim for Eq. (3)–(4) (vanishing diagonal penalty on repeated
  occupations, unbounded negative off-diagonal expectation on valid-tour superpositions, and a
  universal no-go theorem for arbitrary Hermitian nearest-neighbour ring Hamiltonians on the 4-city
  linear TSP).
* `Papers.«arxiv-2102.13298».minEigenval_pairwiseQuditHamiltonian`,
  `Papers.«arxiv-2102.13298».pairwiseQuditHamiltonian_groundState_iff`: exact TSP ground-state
  theorem for the pairwise two-qudit Hamiltonian (`N(N - 1)/2` couplings, strictly sparser than
  QUBO's `2 N² (N - 1)`).
* `Papers.«arxiv-2102.13298».finrank_binaryEncodedQubits`,
  `Papers.«arxiv-2102.13298».minEigenval_binaryEncodeHamiltonian`: dimension and ground-energy
  preservation under binary encoding into qubits (`70060.tex:147`).
-/

public section

open PaperLib PaperLib.Optimization
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2102_13298

/-! ### Helper: expectation value on `ket a` and `ket a - ket b` -/

private lemma toEuclideanLin_ofLp {X : Type*} [Fintype X] [DecidableEq X]
    (H : Matrix X X ℂ) (v : EuclideanSpace ℂ X) (x : X) :
    (H.toEuclideanLin v).ofLp x = ∑ y : X, H x y * v.ofLp y := by
  rfl

private lemma inner_ket_ket {X : Type*} [Fintype X] [DecidableEq X] (H : Matrix X X ℂ) (a b : X) :
    ⟪Cslib.Quantum.ket a, H.toEuclideanLin (Cslib.Quantum.ket b)⟫_ℂ = H a b := by
  rw [PiLp.inner_apply, Finset.sum_eq_single a]
  · rw [toEuclideanLin_ofLp, Cslib.Quantum.ket_apply]
    simp [Cslib.Quantum.ket_apply]
  · intro x _ hxa; simp [Cslib.Quantum.ket_apply, hxa]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma rayleighQuot_ket {X : Type*} [Fintype X] [DecidableEq X] {H : Matrix X X ℂ}
    (hH : H.IsHermitian) (a : X) :
    PaperLib.Matrix.IsHermitian.rayleighQuot hH (Cslib.Quantum.ket a) = Complex.re (H a a) := by
  rw [PaperLib.Matrix.IsHermitian.rayleighQuot_of_norm_eq_one hH (Cslib.Quantum.norm_ket a),
    inner_ket_ket]
  rfl

private lemma ket_ne_zero {X : Type*} [DecidableEq X] (a : X) :
    (Cslib.Quantum.ket a : EuclideanSpace ℂ X) ≠ 0 := by
  intro h
  have ha := congr_fun (congr_arg WithLp.ofLp h) a
  simp [Cslib.Quantum.ket_apply] at ha

private lemma ket_sub_ket_norm_sq {X : Type*} [Fintype X] [DecidableEq X] {a b : X} (hab : a ≠ b) :
    ‖(Cslib.Quantum.ket a - Cslib.Quantum.ket b : EuclideanSpace ℂ X)‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsub :
      ∑ x : X, ‖(Cslib.Quantum.ket a - Cslib.Quantum.ket b).ofLp x‖ ^ 2 =
        ∑ x ∈ ({a, b} : Finset X), ‖(Cslib.Quantum.ket a - Cslib.Quantum.ket b).ofLp x‖ ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [Cslib.Quantum.ket_apply, hx.1, hx.2]
  rw [hsub, Finset.sum_pair hab]
  simp [Cslib.Quantum.ket_apply, hab, Ne.symm hab]
  norm_num

private lemma ket_sub_ket_ne_zero {X : Type*} [DecidableEq X] {a b : X} (hab : a ≠ b) :
    (Cslib.Quantum.ket a - Cslib.Quantum.ket b : EuclideanSpace ℂ X) ≠ 0 := by
  intro h
  have ha := congr_fun (congr_arg WithLp.ofLp h) a
  simp [Cslib.Quantum.ket_apply, hab] at ha

private lemma rayleighQuot_ket_sub_ket {X : Type*} [Fintype X] [DecidableEq X] {H : Matrix X X ℂ}
    (hH : H.IsHermitian) {a b : X} (hab : a ≠ b) :
    PaperLib.Matrix.IsHermitian.rayleighQuot hH (Cslib.Quantum.ket a - Cslib.Quantum.ket b) =
      (Complex.re (H a a) + Complex.re (H b b) - 2 * Complex.re (H a b)) / 2 := by
  rw [PaperLib.Matrix.IsHermitian.rayleighQuot_def, ket_sub_ket_norm_sq hab]
  congr 1
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_ket_ket, inner_ket_ket,
    inner_ket_ket, inner_ket_ket]
  have hba : Complex.re (H b a) = Complex.re (H a b) := by
    have := congr_fun (congr_fun hH a) b
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at this
    rw [← this, Complex.conj_re]
  change (H a a - H a b - (H b a - H b b)).re = _
  simp only [Complex.sub_re, hba]
  ring

private lemma isHermitian_finset_sum {ι X : Type*} (s : Finset ι) (f : ι → Matrix X X ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.IsHermitian]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma minEigenval_of_mat_eq {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {A B : Matrix X X ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    PaperLib.Matrix.IsHermitian.minEigenval hA = PaperLib.Matrix.IsHermitian.minEigenval hB := by
  subst h; rfl

private lemma rayleighQuot_of_mat_eq {X : Type*} [Fintype X] [DecidableEq X]
    {A B : Matrix X X ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ψ : EuclideanSpace ℂ X) :
    PaperLib.Matrix.IsHermitian.rayleighQuot hA ψ =
      PaperLib.Matrix.IsHermitian.rayleighQuot hB ψ := by
  subst h; rfl

/-! ### 1. Global many-qudit Hamiltonian Eq. (2) (`\label{eq:hamiltonian}`, `70060.tex:124–132`) -/

/-- Diagonal energy profile of Eq. (2) (`\label{eq:hamiltonian}`, `70060.tex:125–129`): returns the
tour length `d_{n_1,n_2} + … + d_{n_N,n_1}` when `n` is a permutation of `Fin N`, and penalty `p`
otherwise. -/
noncomputable def quditDiagEnergy {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) (p : ℝ)
    (n : Fin N → Fin N) : ℝ := by
  classical
  exact if IsValidTour n then tourLength d n else p

@[simp]
theorem quditDiagEnergy_of_isValidTour {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) (p : ℝ)
    {n : Fin N → Fin N} (hn : IsValidTour n) :
    quditDiagEnergy d p n = tourLength d n := by
  classical
  simp [quditDiagEnergy, hn]

@[simp]
theorem quditDiagEnergy_perm {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) (p : ℝ)
    (π : Equiv.Perm (Fin N)) :
    quditDiagEnergy d p π = tourLength d π :=
  quditDiagEnergy_of_isValidTour d p (isValidTour_perm π)

@[simp]
theorem quditDiagEnergy_of_not_isValidTour {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (p : ℝ) {n : Fin N → Fin N} (hn : ¬IsValidTour n) :
    quditDiagEnergy d p n = p := by
  classical
  simp [quditDiagEnergy, hn]

/-- The classical minimum of `quditDiagEnergy d p` over `(Fin N → Fin N)` equals `optTourLength d`
whenever `optTourLength d ≤ p`. -/
theorem inf_quditDiagEnergy {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) {p : ℝ}
    (hp : optTourLength d ≤ p) :
    Finset.univ.inf' Finset.univ_nonempty (quditDiagEnergy d p) = optTourLength d := by
  apply le_antisymm
  · obtain ⟨π₀, hπ₀⟩ := exists_isOptimalTour d
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ (⇑π₀))) ?_
    rw [quditDiagEnergy_perm, hπ₀.tourLength_eq]
  · refine Finset.le_inf' _ _ fun n _ ↦ ?_
    by_cases hn : IsValidTour n
    · rw [quditDiagEnergy_of_isValidTour d p hn]
      exact optTourLength_le_of_isValidTour d hn
    · rw [quditDiagEnergy_of_not_isValidTour d p hn]
      exact hp

/-- **Diagonal many-qudit Hamiltonian** (`70060.tex:124–129`, `\label{eq:hamiltonian}`, with zero
off-diagonal entries `⟨n|H|n'⟩ = 0` for `n ≠ n'`): acts on `QuditTSPSpace N` of dimension
`N^N = 2^{N log₂ N}`. -/
noncomputable def diagQuditHamiltonian {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) (p : ℝ) :
    Matrix (Fin N → Fin N) (Fin N → Fin N) ℂ :=
  diagHamiltonian (quditDiagEnergy d p)

/-- `diagQuditHamiltonian d p` is Hermitian. -/
theorem isHermitian_diagQuditHamiltonian {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (p : ℝ) : (diagQuditHamiltonian d p).IsHermitian :=
  isHermitian_diagHamiltonian (quditDiagEnergy d p)

/-- Cyclic shift invariance of matrix elements of `diagQuditHamiltonian d p`. -/
theorem diagQuditHamiltonian_cyclicShift {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (p : ℝ) (a b : Fin N → Fin N) :
    diagQuditHamiltonian d p (cyclicShift a) (cyclicShift b) = diagQuditHamiltonian d p a b := by
  have hinj : Function.Injective (cyclicShift (N := N)) := fun x y h ↦
    funext fun k ↦ by
      have hk := congr_fun h (prevPos k)
      rw [cyclicShift_apply, cyclicShift_apply, nextPos_prevPos] at hk
      exact hk
  have hqe : quditDiagEnergy d p (cyclicShift a) = quditDiagEnergy d p a := by
    by_cases ha : IsValidTour a
    · rw [quditDiagEnergy_of_isValidTour d p ((isValidTour_cyclicShift a).mpr ha),
        quditDiagEnergy_of_isValidTour d p ha, tourLength_cyclicShift]
    · rw [quditDiagEnergy_of_not_isValidTour d p (mt (isValidTour_cyclicShift a).mp ha),
        quditDiagEnergy_of_not_isValidTour d p ha]
  by_cases hab : a = b
  · subst hab; simp [diagQuditHamiltonian, hqe]
  · have hab' : cyclicShift a ≠ cyclicShift b := fun h ↦ hab (hinj h)
    simp [diagQuditHamiltonian, diagHamiltonian_apply_ne _ hab, diagHamiltonian_apply_ne _ hab']

/-- Every valid-tour basis state `|n⟩` is an eigenstate of `diagQuditHamiltonian d p` with
eigenvalue `tourLength d n`. -/
theorem diagQuditHamiltonian_toEuclideanLin_ket_valid {N : ℕ} [NeZero N]
    (d : Matrix (Fin N) (Fin N) ℝ) (p : ℝ) {n : Fin N → Fin N} (hn : IsValidTour n) :
    (diagQuditHamiltonian d p).toEuclideanLin (Cslib.Quantum.ket n) =
      (tourLength d n : ℂ) • Cslib.Quantum.ket n := by
  rw [diagQuditHamiltonian, Cslib.Quantum.ket, diagHamiltonian_toEuclideanLin_single,
    quditDiagEnergy_of_isValidTour d p hn]

/-- **Exact ground energy of the diagonal many-qudit Hamiltonian** (`70060.tex:124–130`): whenever
`optTourLength d ≤ p`, the smallest eigenvalue of `diagQuditHamiltonian d p` on `QuditTSPSpace N`
equals the minimum TSP tour length `optTourLength d`. -/
theorem minEigenval_diagQuditHamiltonian {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) {p : ℝ}
    (hp : optTourLength d ≤ p) :
    PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_diagQuditHamiltonian d p) =
      optTourLength d := by
  have hmat : diagQuditHamiltonian d p = diagHamiltonian (quditDiagEnergy d p) := rfl
  rw [minEigenval_of_mat_eq hmat (isHermitian_diagQuditHamiltonian d p)
      (isHermitian_diagHamiltonian (quditDiagEnergy d p)),
    minEigenval_diagHamiltonian, inf_quditDiagEnergy d hp]

/-- **Exact ground-state characterization of `diagQuditHamiltonian d p`** (`70060.tex:124–132`):
under the strict exclusion penalty `optTourLength d < p`, a nonzero many-qudit state
`ψ : QuditTSPSpace N` achieves the ground energy if and only if every basis configuration `n` in its
support is a valid permutation `⇑π` solving the TSP (`IsOptimalTour d π`). -/
theorem diagQuditHamiltonian_groundState_iff {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    {p : ℝ} (hp : optTourLength d < p) {ψ : QuditTSPSpace N} (hψ : ψ ≠ 0) :
    PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_diagQuditHamiltonian d p) ψ =
        PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_diagQuditHamiltonian d p) ↔
      ∀ n : Fin N → Fin N, ψ.ofLp n ≠ 0 →
        ∃ π : Equiv.Perm (Fin N), n = ⇑π ∧ IsOptimalTour d π := by
  have hmat : diagQuditHamiltonian d p = diagHamiltonian (quditDiagEnergy d p) := rfl
  rw [rayleighQuot_of_mat_eq hmat (isHermitian_diagQuditHamiltonian d p)
      (isHermitian_diagHamiltonian (quditDiagEnergy d p)) ψ,
    minEigenval_of_mat_eq hmat (isHermitian_diagQuditHamiltonian d p)
      (isHermitian_diagHamiltonian (quditDiagEnergy d p)),
    rayleighQuot_diagHamiltonian_eq_minEigenval_iff _ hψ]
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  rw [inf_quditDiagEnergy d (le_of_lt hp)]
  constructor
  · intro heq
    by_cases hn : IsValidTour n
    · let π : Equiv.Perm (Fin N) := Equiv.ofBijective n hn.bijective
      rw [quditDiagEnergy_of_isValidTour d p hn] at heq
      exact ⟨π, rfl, IsOptimalTour.of_tourLength_eq heq⟩
    · rw [quditDiagEnergy_of_not_isValidTour d p hn] at heq
      linarith
  · rintro ⟨π, rfl, hopt⟩
    rw [quditDiagEnergy_perm, hopt.tourLength_eq]

/-- **Literal Eq. (2) many-qudit matrix** (`70060.tex:124–132`), combining diagonal Eq. (2) with the
explicit off-diagonal clause `⟨n|H|n'⟩ = p` for `n ≠ n'` (`70060.tex:132`). -/
noncomputable def literalQuditHamiltonian {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (p : ℝ) : Matrix (Fin N → Fin N) (Fin N → Fin N) ℂ :=
  Matrix.of fun n n' ↦ if n = n' then (quditDiagEnergy d p n : ℂ) else (p : ℂ)

/-- `literalQuditHamiltonian d p` is Hermitian for all real `d` and `p`. -/
theorem isHermitian_literalQuditHamiltonian {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (p : ℝ) : (literalQuditHamiltonian d p).IsHermitian := by
  ext n n'
  by_cases h : n = n'
  · subst h; simp [literalQuditHamiltonian]
  · simp [literalQuditHamiltonian, h, Ne.symm h]

/-- Cyclic shift invariance of matrix elements of `literalQuditHamiltonian d p`. -/
theorem literalQuditHamiltonian_cyclicShift {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (p : ℝ) (a b : Fin N → Fin N) :
    literalQuditHamiltonian d p (cyclicShift a) (cyclicShift b) =
      literalQuditHamiltonian d p a b := by
  have hinj : Function.Injective (cyclicShift (N := N)) := fun x y h ↦
    funext fun k ↦ by
      have hk := congr_fun h (prevPos k)
      rw [cyclicShift_apply, cyclicShift_apply, nextPos_prevPos] at hk
      exact hk
  by_cases hab : a = b
  · subst hab
    by_cases ha : IsValidTour a
    · simp [literalQuditHamiltonian, (isValidTour_cyclicShift a).mpr ha, ha]
    · simp [literalQuditHamiltonian, mt (isValidTour_cyclicShift a).mp ha, ha]
  · simp [literalQuditHamiltonian, hab, show cyclicShift a ≠
    cyclicShift b from fun h ↦ hab (hinj h)]

/-- Computational-basis expectation values of `literalQuditHamiltonian d p` reproduce Eq. (2). -/
theorem rayleighQuot_literalQuditHamiltonian_ket {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (p : ℝ) (n : Fin N → Fin N) :
    PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_literalQuditHamiltonian d p)
        (Cslib.Quantum.ket n) = quditDiagEnergy d p n := by
  rw [rayleighQuot_ket]
  simp [literalQuditHamiltonian]

/-- Minimizing `literalQuditHamiltonian d p` over pure computational-basis product states
`{|n⟩ : n ∈ (Fin N)^N}` achieves `optTourLength d` strictly on optimal TSP tours when
`optTourLength d < p`. -/
theorem literalQuditHamiltonian_ket_minimizer_iff {N : ℕ} [NeZero N]
    (d : Matrix (Fin N) (Fin N) ℝ) {p : ℝ} (hp : optTourLength d < p) (n : Fin N → Fin N) :
    (∀ n' : Fin N → Fin N,
        PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_literalQuditHamiltonian d p)
            (Cslib.Quantum.ket n) ≤
          PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_literalQuditHamiltonian d p)
            (Cslib.Quantum.ket n')) ↔
      ∃ π : Equiv.Perm (Fin N), n = ⇑π ∧ IsOptimalTour d π := by
  simp_rw [rayleighQuot_literalQuditHamiltonian_ket]
  constructor
  · intro hmin
    obtain ⟨π₀, hπ₀⟩ := exists_isOptimalTour d
    have hle : quditDiagEnergy d p n ≤ optTourLength d := by
      simpa [hπ₀.tourLength_eq] using hmin π₀
    by_cases hn : IsValidTour n
    · let π := Equiv.ofBijective n hn.bijective
      rw [quditDiagEnergy_of_isValidTour d p hn] at hle
      exact ⟨π, rfl,
        IsOptimalTour.of_tourLength_eq (le_antisymm hle (optTourLength_le_tourLength d π))⟩
    · rw [quditDiagEnergy_of_not_isValidTour d p hn] at hle
      linarith
  · rintro ⟨π, rfl, hopt⟩ n'
    rw [quditDiagEnergy_perm, hopt.tourLength_eq, ← inf_quditDiagEnergy d (le_of_lt hp)]
    exact Finset.inf'_le _ (Finset.mem_univ n')

/-- **Off-diagonal superposition discrepancy for literal Eq. (2)** (`70060.tex:132`): for `N ≥ 2`
and any sufficiently large penalty `p`, an antisymmetric superposition `|π₀⟩ - |π₁⟩` of two valid
tours achieves Rayleigh quotient `(L(π₀) + L(π₁))/2 - p < optTourLength d`, driving the quantum
ground energy of `literalQuditHamiltonian d p` strictly below `optTourLength d` (and to `-∞` as
`p → +∞`). -/
theorem literalQuditHamiltonian_minEigenval_lt_optTourLength {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (d : Matrix (Fin N) (Fin N) ℝ) {p : ℝ}
    (hp : ∀ π : Equiv.Perm (Fin N), (tourLength d π - optTourLength d) / 2 < p) :
    PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_literalQuditHamiltonian d p) <
      optTourLength d := by
  obtain ⟨π₀, hπ₀⟩ := exists_isOptimalTour d
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun he ↦ by have := congr_arg Fin.val he; norm_num [i₀, i₁] at this
  let π₁ : Equiv.Perm (Fin N) := (Equiv.swap i₀ i₁).trans π₀
  have hne : (⇑π₀ : Fin N → Fin N) ≠ ⇑π₁ := fun h ↦ by
    have h0 : π₀ i₀ = π₀ (Equiv.swap i₀ i₁ i₀) := congr_fun h i₀
    rw [Equiv.swap_apply_left] at h0
    exact h01 (π₀.injective h0)
  have hle := PaperLib.Matrix.IsHermitian.minEigenval_le_rayleighQuot
    (isHermitian_literalQuditHamiltonian d p) (ket_sub_ket_ne_zero hne)
  have h00 : Complex.re (literalQuditHamiltonian d p π₀ π₀) = optTourLength d := by
    simp [literalQuditHamiltonian, hπ₀.tourLength_eq]
  have h11 : Complex.re (literalQuditHamiltonian d p π₁ π₁) = tourLength d π₁ := by
    simp [literalQuditHamiltonian]
  have h01' : Complex.re (literalQuditHamiltonian d p π₀ π₁) = p := by
    simp [literalQuditHamiltonian, hne]
  rw [rayleighQuot_ket_sub_ket _ hne, h00, h11, h01'] at hle
  linarith [hp π₁]

/-- **Exact zero-eigenvalue invalid state of literal Eq. (2)** (`70060.tex:132`): for every `N ≥ 2`,
every `d`, and every `p ∈ ℝ`, the antisymmetric superposition `|0,…,0⟩ - |1,…,1⟩` of two distinct
invalid configurations is an exact nonzero `0`-eigenvector of `literalQuditHamiltonian d p`, so
`minEigenval ≤ 0` regardless of how large `p` is chosen. -/
theorem literalQuditHamiltonian_invalid_zero_eigenvector {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (d : Matrix (Fin N) (Fin N) ℝ) (p : ℝ) :
    let c₀ : Fin N → Fin N := fun _ ↦ ⟨0, by omega⟩
    let c₁ : Fin N → Fin N := fun _ ↦ ⟨1, by omega⟩
    let ψ : QuditTSPSpace N := Cslib.Quantum.ket c₀ - Cslib.Quantum.ket c₁
    ¬IsValidTour c₀ ∧ ¬IsValidTour c₁ ∧ ψ ≠ 0 ∧
      (literalQuditHamiltonian d p).toEuclideanLin ψ = 0 ∧
      PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_literalQuditHamiltonian d p) ≤ 0 := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := congr_arg Fin.val h; norm_num [i₀, i₁] at this
  let c₀ : Fin N → Fin N := fun _ ↦ i₀
  let c₁ : Fin N → Fin N := fun _ ↦ i₁
  have hc0 : ¬IsValidTour c₀ := fun h ↦ h01 (h.injective (rfl : c₀ i₀ = c₀ i₁))
  have hc1 : ¬IsValidTour c₁ := fun h ↦ h01 (h.injective (rfl : c₁ i₀ = c₁ i₁))
  have hcne : c₀ ≠ c₁ := fun h ↦ h01 (congr_fun h i₀)
  have heig : (literalQuditHamiltonian d p).toEuclideanLin
      (Cslib.Quantum.ket c₀ - Cslib.Quantum.ket c₁) = 0 := by
    ext m
    simp only [map_sub, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply,
      toEuclideanLin_ofLp, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, literalQuditHamiltonian, Matrix.of_apply]
    by_cases hm0 : m = c₀
    · subst hm0; simp [hc0, hcne]
    · by_cases hm1 : m = c₁
      · subst hm1; simp [hc1, hm0]
      · simp [hm0, hm1]
  have hq : PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_literalQuditHamiltonian d p)
      (Cslib.Quantum.ket c₀ - Cslib.Quantum.ket c₁) = 0 := by
    rw [PaperLib.Matrix.IsHermitian.rayleighQuot_def, heig, inner_zero_right]
    simp
  exact ⟨hc0, hc1, ket_sub_ket_ne_zero hcne, heig,
    hq ▸ PaperLib.Matrix.IsHermitian.minEigenval_le_rayleighQuot _ (ket_sub_ket_ne_zero hcne)⟩

/-! ### 2. Two-qudit operator Eq. (3) and nearest-neighbour ring Hamiltonian Eq. (4) -/

/-- Complex-valued Kronecker delta `δ_{x,y}` (`70060.tex:136–139`). -/
def kroneckerDelta {α : Type*} [DecidableEq α] (x y : α) : ℂ :=
  if x = y then 1 else 0

/-- The literal two-qudit operator `D̂` of Eq. (3) (`\label{eq:twobody}`, `70060.tex:136`):
`⟨i, j | D̂ | ℓ, m⟩ = d_{i,j} δ_{i,ℓ} δ_{j,m} + p' (2 - δ_{i,ℓ} - δ_{j,m})`. -/
def twoBodyOp {N : ℕ} (d : Matrix (Fin N) (Fin N) ℝ) (p' : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun u v ↦
    (d u.1 u.2 : ℂ) * kroneckerDelta u.1 v.1 * kroneckerDelta u.2 v.2 +
      (p' : ℂ) * (2 - kroneckerDelta u.1 v.1 - kroneckerDelta u.2 v.2)

/-- `twoBodyOp d p'` is Hermitian for every real matrix `d` and real penalty `p'`. -/
theorem isHermitian_twoBodyOp {N : ℕ} (d : Matrix (Fin N) (Fin N) ℝ) (p' : ℝ) :
    (twoBodyOp d p').IsHermitian := by
  ext ⟨i, j⟩ ⟨l, m⟩
  simp only [Matrix.conjTranspose_apply, twoBodyOp, Matrix.of_apply, kroneckerDelta,
    eq_comm (a := l) (b := i), eq_comm (a := m) (b := j)]
  by_cases hi : i = l <;> by_cases hj : j = m <;> simp [hi, hj]

/-- Every diagonal entry `⟨i, j | D̂ | i, j⟩` of Eq. (3) equals `d_{i,j}` (the `p'` term vanishes
identically on the diagonal, even when `i = j`!). -/
@[simp]
theorem twoBodyOp_diag {N : ℕ} (d : Matrix (Fin N) (Fin N) ℝ) (p' : ℝ) (i j : Fin N) :
    twoBodyOp d p' (i, j) (i, j) = (d i j : ℂ) := by
  simp only [twoBodyOp, Matrix.of_apply, kroneckerDelta, ↓reduceIte]
  ring

/-- When both qudit levels change (`i ≠ l` and `j ≠ m`), `⟨i, j | D̂ | l, m⟩ = 2 p'`. -/
theorem twoBodyOp_offDiag_both {N : ℕ} (d : Matrix (Fin N) (Fin N) ℝ) (p' : ℝ) {i j l m : Fin N}
    (hi : i ≠ l) (hj : j ≠ m) : twoBodyOp d p' (i, j) (l, m) = 2 * (p' : ℂ) := by
  simp [twoBodyOp, kroneckerDelta, hi, hj, mul_comm]

/-- Canonical identification of local two-site configurations `({a, b} : Finset (Fin N)) → Fin N`
with ordered pairs `Fin N × Fin N` for distinct sites `a ≠ b`. -/
def pairConfigEquiv {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    (({a, b} : Finset (Fin N)) → Fin N) ≃ Fin N × Fin N where
  toFun f := (f ⟨a, by simp⟩, f ⟨b, by simp⟩)
  invFun p x := if x.1 = a then p.1 else p.2
  left_inv f := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp
    · simp [hab.symm]
  right_inv p := by simp [hab.symm]

/-- Cylinder extension `M^{(ℋ_a ⊗ ℋ_b)}` of a two-qudit operator `M` onto the full `N`-qudit space,
acting as `M` on sites `(a, b)` and as the identity `1` on all other sites (`70060.tex:141–143`). -/
def twoQuditCylinder {N : ℕ} (a b : Fin N) (_hab : a ≠ b)
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    Matrix (Fin N → Fin N) (Fin N → Fin N) ℂ :=
  Matrix.of fun n n' ↦
    if ∀ k : Fin N, k ≠ a → k ≠ b → n k = n' k then M (n a, n b) (n' a, n' b) else 0

/-- Exact agreement between `twoQuditCylinder` and the canonical quantum-spin local-algebra
inclusion `TauCeti.QuantumSpin.inclusion : A_{a,b} →⋆ₐ A_univ`. -/
theorem twoQuditCylinder_eq_tauCeti_inclusion {N : ℕ} (a b : Fin N) (hab : a ≠ b)
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    twoQuditCylinder a b hab M =
      (TauCeti.QuantumSpin.inclusion (Finset.subset_univ ({a, b} : Finset (Fin N)))
        (M.submatrix (pairConfigEquiv hab) (pairConfigEquiv hab))).submatrix
        (fun (n : Fin N → Fin N) (x : (Finset.univ : Finset (Fin N))) ↦ n x.1)
        (fun (n : Fin N → Fin N) (x : (Finset.univ : Finset (Fin N))) ↦ n x.1) := by
  ext n n'
  simp only [twoQuditCylinder, Matrix.of_apply, Matrix.submatrix_apply,
    TauCeti.QuantumSpin.inclusion_apply, Finset.mem_insert, Finset.mem_singleton, not_or,
    Subtype.forall, Finset.mem_univ, forall_true_left]
  have hcond : (∀ k : Fin N, k ≠ a → k ≠ b → n k = n' k) ↔
      ∀ k : Fin N, ¬k = a ∧ ¬k = b → n k = n' k :=
    forall_congr' fun _ ↦ and_imp.symm
  simp only [hcond]
  split_ifs <;> rfl

/-- Cylinder extension preserves Hermiticity of two-qudit operators. -/
theorem isHermitian_twoQuditCylinder {N : ℕ} {a b : Fin N} (hab : a ≠ b)
    {M : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ} (hM : M.IsHermitian) :
    (twoQuditCylinder a b hab M).IsHermitian := by
  ext n n'
  simp only [Matrix.conjTranspose_apply, twoQuditCylinder, Matrix.of_apply]
  have hcond : (∀ k, k ≠ a → k ≠ b → n' k = n k) ↔ ∀ k, k ≠ a → k ≠ b → n k = n' k :=
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ eq_comm
  simp only [hcond]
  split_ifs
  · exact congr_fun (congr_fun hM (n a, n b)) (n' a, n' b)
  · simp

@[simp]
theorem twoQuditCylinder_diag {N : ℕ} {a b : Fin N} (hab : a ≠ b)
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (n : Fin N → Fin N) :
    twoQuditCylinder a b hab M n n = M (n a, n b) (n a, n b) := by
  simp [twoQuditCylinder]

/-- General translation-invariant 1D nearest-neighbour periodic ring Hamiltonian
`∑_{k=1}^N M^{(ℋ_k ⊗ ℋ_{k+1})}` built from any two-qudit matrix `M` (`70060.tex:141`). -/
def ringHamiltonianOf {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    Matrix (Fin N → Fin N) (Fin N → Fin N) ℂ :=
  ∑ k : Fin N, twoQuditCylinder k (nextPos k) (nextPos_ne_self hN k).symm M

/-- `ringHamiltonianOf hN M` is Hermitian whenever `M` is Hermitian. -/
theorem isHermitian_ringHamiltonianOf {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {M : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ} (hM : M.IsHermitian) :
    (ringHamiltonianOf hN M).IsHermitian :=
  isHermitian_finset_sum Finset.univ _ fun k _ ↦
    isHermitian_twoQuditCylinder (nextPos_ne_self hN k).symm hM

/-- The literal many-qudit nearest-neighbour ring Hamiltonian Eq. (4)
(`\label{eq:twobodyhamiltonian}`, `70060.tex:141`):
`Ĥ = D̂^{(ℋ_1 ⊗ ℋ_2)} + D̂^{(ℋ_2 ⊗ ℋ_3)} + … + D̂^{(ℋ_N ⊗ ℋ_1)}` with `D̂` from Eq. (3). -/
def ringQuditHamiltonian {N : ℕ} [NeZero N] (hN : 2 ≤ N) (d : Matrix (Fin N) (Fin N) ℝ)
    (p' : ℝ) : Matrix (Fin N → Fin N) (Fin N → Fin N) ℂ :=
  ringHamiltonianOf hN (twoBodyOp d p')

/-- `ringQuditHamiltonian hN d p'` is Hermitian. -/
theorem isHermitian_ringQuditHamiltonian {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (d : Matrix (Fin N) (Fin N) ℝ) (p' : ℝ) : (ringQuditHamiltonian hN d p').IsHermitian :=
  isHermitian_ringHamiltonianOf hN (isHermitian_twoBodyOp d p')

/-- Exact diagonal matrix element of Eq. (4): for **every** computational basis state `|n⟩` (valid
or invalid), `⟨n | Ĥ | n⟩ = ∑_k d_{n_k, n_{k+1}} = tourLength d n`, independent of `p'`. -/
@[simp]
theorem ringQuditHamiltonian_diag {N : ℕ} [NeZero N] (hN : 2 ≤ N) (d : Matrix (Fin N) (Fin N) ℝ)
    (p' : ℝ) (n : Fin N → Fin N) :
    ringQuditHamiltonian hN d p' n n = (tourLength d n : ℂ) := by
  rw [tourLength_eq_sum]
  simp [ringQuditHamiltonian, ringHamiltonianOf, Matrix.sum_apply]

/-- Cyclic shift invariance of matrix elements of `ringQuditHamiltonian hN d p'`. -/
theorem ringQuditHamiltonian_cyclicShift {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (d : Matrix (Fin N) (Fin N) ℝ) (p' : ℝ) (a b : Fin N → Fin N) :
    ringQuditHamiltonian hN d p' (cyclicShift a) (cyclicShift b) =
      ringQuditHamiltonian hN d p' a b := by
  simp only [ringQuditHamiltonian, ringHamiltonianOf, Matrix.sum_apply]
  rw [← Equiv.sum_comp (nextPosEquiv N) fun k ↦
    twoQuditCylinder k (nextPos k) (nextPos_ne_self hN k).symm (twoBodyOp d p') a b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [twoQuditCylinder, Matrix.of_apply, cyclicShift_apply, nextPosEquiv_apply]
  have hcond :
      (∀ m : Fin N, m ≠ k → m ≠ nextPos k → a (nextPos m) = b (nextPos m)) ↔
        ∀ m : Fin N, m ≠ nextPos k → m ≠ nextPos (nextPos k) → a m = b m :=
    ⟨fun h m hm1 hm2 ↦ by
      simpa using h (prevPos m) (fun he ↦ hm1 (by rw [← he, nextPos_prevPos]))
        (fun he ↦ hm2 (by rw [← he, nextPos_prevPos])),
     fun h m hm1 hm2 ↦ h (nextPos m)
        (fun he ↦ hm1 (by rw [← prevPos_nextPos m, he, prevPos_nextPos]))
        (fun he ↦ hm2 (by rw [← prevPos_nextPos m, he, prevPos_nextPos]))⟩
  simp only [hcond]

/-- **Valid-tour expectation identity for Eq. (4)** (`70060.tex:143`): every computational basis
state `|π⟩` corresponding to a valid city tour `π : Equiv.Perm (Fin N)` has energy equal to the
closed tour distance `tourLength d π`. -/
theorem ringQuditHamiltonian_validTour_ket_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (d : Matrix (Fin N) (Fin N) ℝ) (p' : ℝ) (π : Equiv.Perm (Fin N)) :
    PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_ringQuditHamiltonian hN d p')
        (Cslib.Quantum.ket (⇑π)) = tourLength d π := by
  rw [rayleighQuot_ket, ringQuditHamiltonian_diag, Complex.ofReal_re]

/-- Minimizing the expectation value of Eq. (4) across valid-tour basis states `{|π⟩ : π ∈ S_N}`
yields optimal TSP tours (`70060.tex:143, 279`). -/
theorem ringQuditHamiltonian_validTour_minimizer_iff {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (d : Matrix (Fin N) (Fin N) ℝ) (p' : ℝ) (π : Equiv.Perm (Fin N)) :
    (∀ π' : Equiv.Perm (Fin N),
        PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_ringQuditHamiltonian hN d p')
            (Cslib.Quantum.ket (⇑π)) ≤
          PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_ringQuditHamiltonian hN d p')
            (Cslib.Quantum.ket (⇑π'))) ↔
      IsOptimalTour d π := by
  simp_rw [ringQuditHamiltonian_validTour_ket_eq]
  exact (isOptimalTour_iff_forall_le d π).symm

/-! ### 3. 1D periodic ring coupling sparsity (`N` couplings, degree `2`, `70060.tex:145`) -/

/-- The 1D periodic nearest-neighbour interaction graph of the `N`-qudit ring Hamiltonian Eq. (4)
(`70060.tex:145`, Fig. 1). -/
def ringCouplingGraph (N : ℕ) [NeZero N] : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ (j = nextPos i ∨ i = nextPos j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Each qudit in `ringCouplingGraph N` (`N ≥ 3`) is coupled to a constant number of `2` other
qudits (`70060.tex:145`, in contrast to `4(N - 1)` for QUBO). -/
theorem degree_ringCouplingGraph {N : ℕ} [NeZero N] (hN : 3 ≤ N) (k : Fin N)
    [DecidableRel (ringCouplingGraph N).Adj] :
    (ringCouplingGraph N).degree k = 2 := by
  have hN2 : 2 ≤ N := by omega
  have hnbhd : (ringCouplingGraph N).neighborFinset k = {nextPos k, prevPos k} := by
    ext j
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change (k ≠ j ∧ (j = nextPos k ∨ k = nextPos j)) ↔ j = nextPos k ∨ j = prevPos k
    constructor
    · rintro ⟨_, h1 | h2⟩
      · exact Or.inl h1
      · exact Or.inr (by rw [h2, prevPos_nextPos])
    · rintro (rfl | rfl)
      · exact ⟨(nextPos_ne_self hN2 k).symm, Or.inl rfl⟩
      · exact ⟨(prevPos_ne_self hN2 k).symm, Or.inr (nextPos_prevPos k).symm⟩
  rw [SimpleGraph.degree, hnbhd, Finset.card_pair (nextPos_ne_prevPos hN k)]

/-- Only `N` qudit-qudit couplings are present in `ringCouplingGraph N` for `N ≥ 3`
(`70060.tex:145`, in contrast to `2 N² (N - 1)` for QUBO). -/
theorem card_edgeFinset_ringCouplingGraph {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    [Fintype (ringCouplingGraph N).edgeSet] :
    (ringCouplingGraph N).edgeFinset.card = N := by
  have : DecidableRel (ringCouplingGraph N).Adj := Classical.decRel (ringCouplingGraph N).Adj
  have hhand := (ringCouplingGraph N).sum_degrees_eq_twice_card_edges
  simp only [degree_ringCouplingGraph hN, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm N 2, SimpleGraph.edgeFinset, Set.toFinset_card] at hhand ⊢
  rw [Fintype.card_eq_nat_card] at hhand ⊢
  omega

/-- Strict coupling sparsity advantage of the 1D qudit ring over the QUBO qubit graph for all
`N ≥ 3`: degree `2 < 4(N - 1)` and total couplings `N < 2 N² (N - 1)` (`70060.tex:104, 145`). -/
theorem ring_sparsity_lt_qubo {N : ℕ} (hN : 3 ≤ N) :
    2 < 4 * (N - 1) ∧ N < 2 * N ^ 2 * (N - 1) := by
  refine ⟨by omega, ?_⟩
  have h1 : 1 < 2 * N * (N - 1) :=
    calc
      1 < 6 * 2 := by norm_num
      _ ≤ (2 * N) * (N - 1) := Nat.mul_le_mul (by omega) (by omega)
  calc
    N = N * 1 := (mul_one N).symm
    _ < N * (2 * N * (N - 1)) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    _ = 2 * N ^ 2 * (N - 1) := by ring

/-! ### 4. Refutations of the unconstrained Eq. (3)–(4) ground-state claim (`70060.tex:143`) -/

/-- **Refutation 1 (vanishing diagonal penalty on repeated occupations)** (`70060.tex:136–143`):
for every `N ≥ 2`, any distance matrix `d` with a zero self-distance `d_{i₀, i₀} = 0` and strictly
positive optimal tour length `0 < optTourLength d`, and **every** real penalty `p' ∈ ℝ`, the
constant repeated-occupation state `|i₀, …, i₀⟩` is invalid yet achieves Eq. (4) expectation value
`0 < optTourLength d`, so the ground energy of `ringQuditHamiltonian hN d p'` never equals
`optTourLength d`. -/
theorem ringQuditHamiltonian_const_ket_lt_optTourLength {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {d : Matrix (Fin N) (Fin N) ℝ} (i₀ : Fin N) (hself : d i₀ i₀ = 0)
    (hpos : 0 < optTourLength d) (p' : ℝ) :
    let c : Fin N → Fin N := fun _ ↦ i₀
    ¬IsValidTour c ∧
      PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_ringQuditHamiltonian hN d p')
        (Cslib.Quantum.ket c) = 0 ∧
      PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_ringQuditHamiltonian hN d p') <
        optTourLength d := by
  let c : Fin N → Fin N := fun _ ↦ i₀
  have hnot : ¬IsValidTour c := fun h ↦ by
    let a₀ : Fin N := ⟨0, by omega⟩
    let a₁ : Fin N := ⟨1, by omega⟩
    have hc_eq : c a₀ = c a₁ := rfl
    have ha_eq : a₀ = a₁ := h.injective hc_eq
    have hv : (0 : ℕ) = 1 := congr_arg Fin.val ha_eq
    omega
  have hq : PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_ringQuditHamiltonian hN d p')
      (Cslib.Quantum.ket c) = 0 := by
    rw [rayleighQuot_ket, ringQuditHamiltonian_diag, Complex.ofReal_re]
    simp [c, hself]
  have hmin : PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_ringQuditHamiltonian hN d p') ≤
      0 :=
    hq ▸ PaperLib.Matrix.IsHermitian.minEigenval_le_rayleighQuot _ (ket_ne_zero c)
  exact ⟨hnot, hq, lt_of_le_of_lt hmin hpos⟩

/-- **Refutation 2 (unbounded negative off-diagonal expectation on valid-tour superpositions)**
(`70060.tex:136–143`): for every `N ≥ 2`, **every** distance matrix `d` (even with arbitrarily large
diagonal entries), and every `p' ≥ 0` satisfying `∀ π, (tourLength d π - optTourLength d) / 4 < p'`,
the antisymmetric superposition `|π₀⟩ - |π₁⟩` of an optimal tour `π₀` and its adjacent-site swap
`π₁` lies purely inside the valid-tour subspace yet achieves Rayleigh quotient strictly below
`optTourLength d` (diverging to `-∞` as `p' → +∞`). -/
theorem ringQuditHamiltonian_minEigenval_lt_optTourLength {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (d : Matrix (Fin N) (Fin N) ℝ) {p' : ℝ} (hp0 : 0 ≤ p')
    (hp' : ∀ π : Equiv.Perm (Fin N), (tourLength d π - optTourLength d) / 4 < p') :
    PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_ringQuditHamiltonian hN d p') <
      optTourLength d := by
  obtain ⟨π₀, hπ₀⟩ := exists_isOptimalTour d
  let k₀ : Fin N := ⟨0, by omega⟩
  let k₁ : Fin N := nextPos k₀
  have hk01 : k₀ ≠ k₁ := (nextPos_ne_self hN k₀).symm
  let π₁ : Equiv.Perm (Fin N) := (Equiv.swap k₀ k₁).trans π₀
  have hπne : (⇑π₀ : Fin N → Fin N) ≠ ⇑π₁ := fun h ↦ by
    have h0 : π₀ k₀ = π₀ (Equiv.swap k₀ k₁ k₀) := congr_fun h k₀
    rw [Equiv.swap_apply_left] at h0
    exact hk01 (π₀.injective h0)
  have hdiff0 : π₀ k₀ ≠ π₁ k₀ := fun h ↦ by
    have h0 : π₀ k₀ = π₀ (Equiv.swap k₀ k₁ k₀) := h
    rw [Equiv.swap_apply_left] at h0
    exact hk01 (π₀.injective h0)
  have hdiff1 : π₀ k₁ ≠ π₁ k₁ := fun h ↦ by
    have h1 : π₀ k₁ = π₀ (Equiv.swap k₀ k₁ k₁) := h
    rw [Equiv.swap_apply_right] at h1
    exact hk01.symm (π₀.injective h1)
  -- Compute the off-diagonal coupling `Re ⟨π₀ | Ĥ | π₁⟩ ≥ 2 p'`.
  have hterm_ge : ∀ k : Fin N,
      (if k = k₀ then 2 * p' else 0) ≤
        Complex.re (twoQuditCylinder k (nextPos k) (nextPos_ne_self hN k).symm
          (twoBodyOp d p') π₀ π₁) := by
    intro k
    by_cases hk : k = k₀
    · subst hk
      have hagree : ∀ m : Fin N, m ≠ k₀ → m ≠ k₁ → π₀ m = π₁ m := fun m hm0 hm1 ↦ by
        simp [π₁, Equiv.swap_apply_of_ne_of_ne hm0 hm1]
      simp only [↓reduceIte, twoQuditCylinder, Matrix.of_apply, show nextPos k₀ = k₁ from rfl,
        twoBodyOp_offDiag_both d p' hdiff0 hdiff1]
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      have hite : (if ∀ k : Fin N, k ≠ k₀ → k ≠ k₁ → π₀ k = π₁ k
          then ((2 * p' : ℝ) : ℂ) else 0) = ((2 * p' : ℝ) : ℂ) := by
        split_ifs; rfl
      rw [hite, Complex.ofReal_re]
    · simp only [hk, ↓reduceIte, twoQuditCylinder, Matrix.of_apply]
      split_ifs with hagree
      · have h0in : k₀ = k ∨ k₀ = nextPos k := by
          by_contra hno
          push Not at hno
          exact hdiff0 (hagree k₀ hno.1 hno.2)
        have h1in : k₁ = k ∨ k₁ = nextPos k := by
          by_contra hno
          push Not at hno
          exact hdiff1 (hagree k₁ hno.1 hno.2)
        have hk1 : k = k₁ := by
          rcases h0in with h0 | h0
          · exact absurd h0.symm hk
          · rcases h1in with h1 | h1
            · exact h1.symm
            · exact absurd (h0.trans h1.symm) hk01
        have hnk : nextPos k = k₀ := by
          rcases h0in with h0 | h0
          · exact absurd h0.symm hk
          · exact h0.symm
        have hd1 : π₀ k ≠ π₁ k := hk1 ▸ hdiff1
        have hd0 : π₀ (nextPos k) ≠ π₁ (nextPos k) := hnk ▸ hdiff0
        rw [twoBodyOp_offDiag_both d p' hd1 hd0, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
          Complex.ofReal_re]
        linarith
      · simp
  have hoff_ge : 2 * p' ≤ Complex.re (ringQuditHamiltonian hN d p' π₀ π₁) := by
    calc
      2 * p' = ∑ k : Fin N, if k = k₀ then 2 * p' else 0 := by simp
      _ ≤ ∑ k : Fin N, Complex.re (twoQuditCylinder k (nextPos k) (nextPos_ne_self hN k).symm
            (twoBodyOp d p') π₀ π₁) := Finset.sum_le_sum fun k _ ↦ hterm_ge k
      _ = Complex.re (ringQuditHamiltonian hN d p' π₀ π₁) := by
        simp [ringQuditHamiltonian, ringHamiltonianOf, Matrix.sum_apply, Complex.re_sum]
  have hle := PaperLib.Matrix.IsHermitian.minEigenval_le_rayleighQuot
    (isHermitian_ringQuditHamiltonian hN d p') (ket_sub_ket_ne_zero hπne)
  rw [rayleighQuot_ket_sub_ket _ hπne, ringQuditHamiltonian_diag, ringQuditHamiltonian_diag,
    Complex.ofReal_re, Complex.ofReal_re, hπ₀.tourLength_eq] at hle
  linarith [hp' π₁]

/-- Unconditional standing-hypothesis witness for the Eq. (3)–(4) refutations on the linear-layout
TSP: for every `N ≥ 2` and **every** real penalty `p' ∈ ℝ`, the ground energy of
`ringQuditHamiltonian hN (linearDist N) p'` is at most `0`, strictly below the optimal TSP tour
length `optTourLength (linearDist N) = 2(N - 1) > 0`. -/
theorem ringQuditHamiltonian_linearDist_groundEnergy_ne_optTourLength {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) (p' : ℝ) :
    0 < optTourLength (linearDist N) ∧
      PaperLib.Matrix.IsHermitian.minEigenval
        (isHermitian_ringQuditHamiltonian hN (linearDist N) p') <
          optTourLength (linearDist N) ∧
      PaperLib.Matrix.IsHermitian.minEigenval
        (isHermitian_ringQuditHamiltonian hN (linearDist N) p') ≠
          optTourLength (linearDist N) := by
  have hpos : 0 < optTourLength (linearDist N) := by
    rw [optTourLength_linearDist]
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlt := (ringQuditHamiltonian_const_ket_lt_optTourLength hN ⟨0, by omega⟩
    (linearDist_self _) hpos p').2.2
  exact ⟨hpos, hlt, ne_of_lt hlt⟩

/-- **Universal nearest-neighbour 1D ring no-go theorem** (`70060.tex:141–145`): on the 4-city
linear TSP (`optTourLength (linearDist 4) = 6`, Fig. 1 and `70060.tex:266` fn 5), **no** Hermitian
two-qudit operator `M` on `ℂ⁴ ⊗ ℂ⁴` yields a translation-invariant nearest-neighbour ring
Hamiltonian `Ĥ = ∑_{k=1}^4 M^{(ℋ_k ⊗ ℋ_{k+1})}` that both matches `tourLength (linearDist 4)` on all
valid tours and achieves ground energy `≥ 6` (one of the invalid two-city oscillations `(1,2,1,2)`
or `(3,4,3,4)` always achieves expectation value `≤ 4 < 6`). -/
theorem no_nearestNeighbor_ring_solves_linearTSP_fin4
    (M : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (hM : M.IsHermitian)
    (htour : ∀ π : Equiv.Perm (Fin 4),
      PaperLib.Matrix.IsHermitian.rayleighQuot
        (isHermitian_ringHamiltonianOf (by norm_num : 2 ≤ 4) hM) (Cslib.Quantum.ket (⇑π)) =
          tourLength (linearDist 4) π) :
    (∃ w : Fin 4 → Fin 4, ¬IsValidTour w ∧
      PaperLib.Matrix.IsHermitian.rayleighQuot
        (isHermitian_ringHamiltonianOf (by norm_num : 2 ≤ 4) hM) (Cslib.Quantum.ket w) ≤ 4) ∧
      PaperLib.Matrix.IsHermitian.minEigenval
        (isHermitian_ringHamiltonianOf (by norm_num : 2 ≤ 4) hM) <
          optTourLength (linearDist 4) := by
  let f : Fin 4 → Fin 4 → ℝ := fun i j ↦ Complex.re (M (i, j) (i, j))
  have hket : ∀ n : Fin 4 → Fin 4,
      PaperLib.Matrix.IsHermitian.rayleighQuot
        (isHermitian_ringHamiltonianOf (by norm_num : 2 ≤ 4) hM) (Cslib.Quantum.ket n) =
          f (n 0) (n 1) + f (n 1) (n 2) + f (n 2) (n 3) + f (n 3) (n 0) := by
    intro n
    rw [rayleighQuot_ket]
    simp only [ringHamiltonianOf, Matrix.sum_apply, twoQuditCylinder_diag,
      Fin.sum_univ_four, nextPos_fin4_zero, nextPos_fin4_one, nextPos_fin4_two, nextPos_fin4_three,
      Complex.add_re, f]
  let evalTour := fun π : Equiv.Perm (Fin 4) ↦ (hket π).symm.trans (htour π)
  -- Six valid 4-city tours whose signed edge incidence cancels to `2(f 0 1 + f 1 0 + f 2 3 + f 3
  -- 2)`.
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.refl (Fin 4)                   -- (0, 1, 2, 3), len 6
  let τ₂ : Equiv.Perm (Fin 4) := Fin.revPerm                          -- (3, 2, 1, 0), len 6
  let τ₃ : Equiv.Perm (Fin 4) := Equiv.swap 2 3                       -- (0, 1, 3, 2), len 6
  let τ₄ : Equiv.Perm (Fin 4) := Fin.revPerm.trans (Equiv.swap 2 3)   -- (2, 3, 1, 0), len 6
  let τ₅ : Equiv.Perm (Fin 4) := Equiv.swap 1 2                       -- (0, 2, 1, 3), len 8
  let τ₆ : Equiv.Perm (Fin 4) := Fin.revPerm.trans (Equiv.swap 1 2)   -- (3, 1, 2, 0), len 8
  have e₁ := evalTour τ₁; have e₂ := evalTour τ₂
  have e₃ := evalTour τ₃; have e₄ := evalTour τ₄
  have e₅ := evalTour τ₅; have e₆ := evalTour τ₆
  simp only [τ₁, τ₂, τ₃, τ₄, τ₅, τ₆, tourLength_fin4, linearDist_apply,
    Equiv.refl_apply, Equiv.trans_apply, Fin.revPerm_apply] at e₁ e₂ e₃ e₄ e₅ e₆
  norm_num [Fin.rev, Equiv.swap_apply_def] at e₁ e₂ e₃ e₄ e₅ e₆
  let w₁ : Fin 4 → Fin 4 := ![0, 1, 0, 1]
  let w₂ : Fin 4 → Fin 4 := ![2, 3, 2, 3]
  have hw₁_not : ¬IsValidTour w₁ := fun h ↦ by
    have h02 : w₁ 0 = w₁ 2 := rfl
    have heq : (0 : Fin 4) = 2 := h.injective h02
    exact absurd heq (by decide)
  have hw₂_not : ¬IsValidTour w₂ := fun h ↦ by
    have h02 : w₂ 0 = w₂ 2 := rfl
    have heq : (0 : Fin 4) = 2 := h.injective h02
    exact absurd heq (by decide)
  have hw₁_eq : PaperLib.Matrix.IsHermitian.rayleighQuot
      (isHermitian_ringHamiltonianOf (by norm_num : 2 ≤ 4) hM) (Cslib.Quantum.ket w₁) =
        2 * (f 0 1 + f 1 0) := by
    rw [hket w₁]; simp only [w₁, Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp; ring
  have hw₂_eq : PaperLib.Matrix.IsHermitian.rayleighQuot
      (isHermitian_ringHamiltonianOf (by norm_num : 2 ≤ 4) hM) (Cslib.Quantum.ket w₂) =
        2 * (f 2 3 + f 3 2) := by
    rw [hket w₂]; simp only [w₂, Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp; ring
  have hsum : 2 * (f 0 1 + f 1 0) + 2 * (f 2 3 + f 3 2) = 8 := by
    linarith [e₁, e₂, e₃, e₄, e₅, e₆]
  have hex : ∃ w : Fin 4 → Fin 4, ¬IsValidTour w ∧
      PaperLib.Matrix.IsHermitian.rayleighQuot
        (isHermitian_ringHamiltonianOf (by norm_num : 2 ≤ 4) hM) (Cslib.Quantum.ket w) ≤ 4 := by
    by_cases h1 : 2 * (f 0 1 + f 1 0) ≤ 4
    · exact ⟨w₁, hw₁_not, hw₁_eq ▸ h1⟩
    · exact ⟨w₂, hw₂_not, hw₂_eq ▸ by linarith⟩
  refine ⟨hex, ?_⟩
  obtain ⟨w, _, hw⟩ := hex
  have hmin := le_trans (PaperLib.Matrix.IsHermitian.minEigenval_le_rayleighQuot _ (ket_ne_zero w))
    hw
  have hopt4 : optTourLength (linearDist 4) = 6 := by rw [optTourLength_linearDist]; norm_num
  linarith

/-! ### 5. Repaired pairwise two-qudit TSP Hamiltonian -/

/-- Diagonal two-qudit distance operator `⟨i, j | D̂₀ | ℓ, m⟩ = d_{i,j} δ_{i,ℓ} δ_{j,m}`. -/
def twoBodyDistOp {N : ℕ} (d : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  twoBodyOp d 0

/-- Diagonal two-qudit repeated-occupation projector
`⟨i, j | Π̂_= | ℓ, m⟩ = δ_{i,j} δ_{i,ℓ} δ_{j,m}` penalizing equal city occupations on a pair of
distinct qudits (`70060.tex:121, 132, 143`). -/
def collisionProj (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.diagonal fun u ↦ if u.1 = u.2 then 1 else 0

/-- Number of unordered pairs of distinct qudits `(k < ℓ)` sharing the same city occupation
`n_k = n_ℓ` (`70060.tex:143`). -/
def collisionCount {N : ℕ} (n : Fin N → Fin N) : ℕ :=
  ((Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.1 < s.2 ∧ n s.1 = n s.2).card

/-- Explicit cardinality formula for `collisionCount n`. -/
theorem collisionCount_eq_card {N : ℕ} (n : Fin N → Fin N) :
    collisionCount n =
      ((Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.1 < s.2 ∧ n s.1 = n s.2).card := by
  rfl

/-- `collisionCount n = 0` if and only if `n` is a valid TSP tour (`IsValidTour n`). -/
theorem collisionCount_eq_zero_iff {N : ℕ} (n : Fin N → Fin N) :
    collisionCount n = 0 ↔ IsValidTour n := by
  rw [isValidTour_iff_injective, collisionCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, forall_true_left, Prod.forall, not_and]
  constructor
  · intro h a b hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hab (h a b hlt)
    · exact heq
    · exact absurd hab.symm (h b a hgt)
  · intro hinj a b hlt hab
    exact (ne_of_lt hlt) (hinj hab)

/-- Every invalid configuration incurs at least one repeated-occupation collision (`≥ 1`). -/
theorem one_le_collisionCount_of_not {N : ℕ} {n : Fin N → Fin N} (hn : ¬IsValidTour n) :
    1 ≤ collisionCount n :=
  Nat.pos_of_ne_zero fun h0 ↦ hn ((collisionCount_eq_zero_iff n).mp h0)

/-- **Repaired two-qudit TSP Hamiltonian**: sum of nearest-neighbour two-qudit distance operators
`∑_k D̂₀^{(ℋ_k ⊗ ℋ_{k+1})}` plus pairwise two-qudit exclusion penalties
`p' ∑_{k < ℓ} Π̂_=^{(ℋ_k ⊗ ℋ_ℓ)}`, realizing the repeated-occupation penalty mechanism described at
`70060.tex:143` via `N(N - 1)/2` two-qudit couplings. -/
def pairwiseQuditHamiltonian {N : ℕ} [NeZero N] (hN : 2 ≤ N) (d : Matrix (Fin N) (Fin N) ℝ)
    (p' : ℝ) : Matrix (Fin N → Fin N) (Fin N → Fin N) ℂ :=
  ringHamiltonianOf hN (twoBodyDistOp d) +
    (p' : ℂ) •
      ∑ s ∈ ((Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.1 < s.2).attach,
        twoQuditCylinder s.1.1 s.1.2 (ne_of_lt (Finset.mem_filter.mp s.2).2) (collisionProj N)

/-- `pairwiseQuditHamiltonian` equals the diagonal Hamiltonian of
`n ↦ tourLength d n + p' * collisionCount n`. -/
theorem pairwiseQuditHamiltonian_eq_diagHamiltonian {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (d : Matrix (Fin N) (Fin N) ℝ) (p' : ℝ) :
    pairwiseQuditHamiltonian hN d p' =
      diagHamiltonian (fun n : Fin N → Fin N ↦ tourLength d n + p' * (collisionCount n : ℝ)) := by
  ext n n'
  by_cases hnn : n = n'
  · subst hnn
    simp only [pairwiseQuditHamiltonian, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, diagHamiltonian_apply_same, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    congr 1
    · exact ringQuditHamiltonian_diag hN d 0 n
    · congr 1
      simp only [twoQuditCylinder_diag, collisionProj, Matrix.diagonal_apply_eq]
      rw [Finset.sum_attach ((Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.1 < s.2)
        (fun s ↦ if n s.1 = n s.2 then (1 : ℂ) else 0)]
      simp [collisionCount, Finset.sum_boole, Finset.filter_filter]
  · simp only [pairwiseQuditHamiltonian, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, diagHamiltonian_apply_ne _ hnn]
    have h1 : ringHamiltonianOf hN (twoBodyDistOp d) n n' = 0 := by
      simp only [ringHamiltonianOf, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [twoQuditCylinder, Matrix.of_apply]
      split_ifs with hagree
      · have hdiff : n k ≠ n' k ∨ n (nextPos k) ≠ n' (nextPos k) := by
          by_contra hboth
          push Not at hboth
          refine hnn (funext fun m ↦ ?_)
          by_cases hm1 : m = k
          · exact hm1 ▸ hboth.1
          · by_cases hm2 : m = nextPos k
            · exact hm2 ▸ hboth.2
            · exact hagree m hm1 hm2
        rcases hdiff with hd1 | hd2
        · simp [twoBodyDistOp, twoBodyOp, kroneckerDelta, hd1]
        · simp [twoBodyDistOp, twoBodyOp, kroneckerDelta, hd2]
      · rfl
    have h2 : ∑ s ∈ ((Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.1 < s.2).attach,
        twoQuditCylinder s.1.1 s.1.2 (ne_of_lt (Finset.mem_filter.mp s.2).2) (collisionProj N)
          n n' = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp only [twoQuditCylinder, Matrix.of_apply]
      split_ifs with hagree
      · have hne_pair : (n s.1.1, n s.1.2) ≠ (n' s.1.1, n' s.1.2) := fun hp ↦
          hnn (funext fun m ↦ by
            by_cases hm1 : m = s.1.1
            · exact hm1 ▸ congr_arg Prod.fst hp
            · by_cases hm2 : m = s.1.2
              · exact hm2 ▸ congr_arg Prod.snd hp
              · exact hagree m hm1 hm2)
        exact Matrix.diagonal_apply_ne _ hne_pair
      · rfl
    simp [h1, h2]

/-- `pairwiseQuditHamiltonian hN d p'` is Hermitian. -/
theorem isHermitian_pairwiseQuditHamiltonian {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (d : Matrix (Fin N) (Fin N) ℝ) (p' : ℝ) : (pairwiseQuditHamiltonian hN d p').IsHermitian := by
  rw [pairwiseQuditHamiltonian_eq_diagHamiltonian]
  exact isHermitian_diagHamiltonian _

/-- **Exact TSP ground energy of the repaired pairwise two-qudit Hamiltonian**: for `N ≥ 2`,
distances bounded below by `-M`, and exclusion penalty `optTourLength d + N M < p'`, the ground
energy of `pairwiseQuditHamiltonian hN d p'` on `QuditTSPSpace N` equals `optTourLength d`. -/
theorem minEigenval_pairwiseQuditHamiltonian {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {d : Matrix (Fin N) (Fin N) ℝ} {M p' : ℝ} (hd : ∀ i j, -M ≤ d i j)
    (hp' : optTourLength d + (N : ℝ) * M < p') :
    PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_pairwiseQuditHamiltonian hN d p') =
      optTourLength d := by
  have heq := pairwiseQuditHamiltonian_eq_diagHamiltonian hN d p'
  rw [minEigenval_of_mat_eq heq _ (isHermitian_diagHamiltonian _), minEigenval_diagHamiltonian]
  have htour_low : ∀ n : Fin N → Fin N, -((N : ℝ) * M) ≤ tourLength d n := fun n ↦ by
    rw [tourLength_eq_sum]
    calc
      -((N : ℝ) * M) = ∑ _k : Fin N, (-M) := by simp
      _ ≤ ∑ k : Fin N, d (n k) (n (nextPos k)) := Finset.sum_le_sum fun k _ ↦ hd _ _
  have hp0 : 0 ≤ p' := by
    obtain ⟨π₀, hπ₀⟩ := exists_isOptimalTour d
    linarith [htour_low π₀, hπ₀.tourLength_eq]
  apply le_antisymm
  · obtain ⟨π₀, hπ₀⟩ := exists_isOptimalTour d
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ (⇑π₀))) ?_
    rw [(collisionCount_eq_zero_iff (⇑π₀)).mpr (isValidTour_perm π₀), Nat.cast_zero, mul_zero,
      add_zero, hπ₀.tourLength_eq]
  · refine Finset.le_inf' _ _ fun n _ ↦ ?_
    by_cases hn : IsValidTour n
    · rw [(collisionCount_eq_zero_iff n).mpr hn, Nat.cast_zero, mul_zero, add_zero]
      exact optTourLength_le_of_isValidTour d hn
    · have hc : (1 : ℝ) ≤ (collisionCount n : ℝ) := by
        exact_mod_cast one_le_collisionCount_of_not hn
      have hmul : p' ≤ p' * (collisionCount n : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hc hp0
      linarith [htour_low n]

/-- **Exact ground-state characterization of `pairwiseQuditHamiltonian`**: for nonnegative distances
`d_{i,j} ≥ 0` and penalty `optTourLength d < p'`, a nonzero `N`-qudit state `ψ : QuditTSPSpace N`
attains the ground energy if and only if every basis configuration in its support is an optimal TSP
tour `π`. -/
theorem pairwiseQuditHamiltonian_groundState_iff {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {d : Matrix (Fin N) (Fin N) ℝ} {p' : ℝ} (hd : ∀ i j, 0 ≤ d i j)
    (hp' : optTourLength d < p') {ψ : QuditTSPSpace N} (hψ : ψ ≠ 0) :
    PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_pairwiseQuditHamiltonian hN d p') ψ =
        PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_pairwiseQuditHamiltonian hN d p') ↔
      ∀ n : Fin N → Fin N, ψ.ofLp n ≠ 0 →
        ∃ π : Equiv.Perm (Fin N), n = ⇑π ∧ IsOptimalTour d π := by
  let E : (Fin N → Fin N) → ℝ := fun n ↦ tourLength d n + p' * (collisionCount n : ℝ)
  have hmat : pairwiseQuditHamiltonian hN d p' = diagHamiltonian E :=
    pairwiseQuditHamiltonian_eq_diagHamiltonian hN d p'
  have hmin_eq := minEigenval_of_mat_eq hmat (isHermitian_pairwiseQuditHamiltonian hN d p')
    (isHermitian_diagHamiltonian E)
  have hray_eq := rayleighQuot_of_mat_eq hmat (isHermitian_pairwiseQuditHamiltonian hN d p')
    (isHermitian_diagHamiltonian E) ψ
  have hinf : Finset.univ.inf' Finset.univ_nonempty E = optTourLength d := by
    rw [← minEigenval_diagHamiltonian E, ← hmin_eq]
    exact minEigenval_pairwiseQuditHamiltonian hN (M := 0)
      (fun i j ↦ by rw [neg_zero]; exact hd i j) (by simpa using hp')
  rw [hray_eq, hmin_eq, rayleighQuot_diagHamiltonian_eq_minEigenval_iff E hψ]
  have hp0 : 0 < p' := lt_of_le_of_lt (optTourLength_nonneg hd) hp'
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  rw [hinf]
  constructor
  · intro heq
    by_cases hn : IsValidTour n
    · let π := Equiv.ofBijective n hn.bijective
      have h0 : collisionCount n = 0 := (collisionCount_eq_zero_iff n).mpr hn
      simp only [E, h0, Nat.cast_zero, mul_zero, add_zero] at heq
      exact ⟨π, rfl, IsOptimalTour.of_tourLength_eq heq⟩
    · have hc : (1 : ℝ) ≤ (collisionCount n : ℝ) := by
        exact_mod_cast one_le_collisionCount_of_not hn
      have hmul : p' ≤ p' * (collisionCount n : ℝ) :=
        by simpa using mul_le_mul_of_nonneg_left hc (le_of_lt hp0)
      have ht : 0 ≤ tourLength d n := tourLength_nonneg hd n
      simp only [E] at heq
      linarith
  · rintro ⟨π, rfl, hopt⟩
    simp only [E, (collisionCount_eq_zero_iff (⇑π)).mpr (isValidTour_perm π), Nat.cast_zero,
      mul_zero, add_zero, hopt.tourLength_eq]

/-- The pairwise exclusion graph uses `N(N - 1)/2` unordered two-qudit couplings, still strictly
fewer by a factor of `4 N` than QUBO's `2 N² (N - 1)` couplings for all `N ≥ 2`. -/
theorem card_pairwiseQuditCouplings {N : ℕ} (hN : 2 ≤ N) :
    ((Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.1 < s.2).card = N * (N - 1) / 2 ∧
      N * (N - 1) / 2 < 2 * N ^ 2 * (N - 1) := by
  have hpart :
      2 * ((Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.1 < s.2).card + N = N ^ 2 := by
    let slt := (Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.1 < s.2
    let sgt := (Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.2 < s.1
    let seq := (Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.1 = s.2
    have hswap : slt.card = sgt.card :=
      Finset.card_bij (fun s _ ↦ s.swap)
        (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun s hs ↦ ⟨s.swap,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩,
          Prod.swap_swap s⟩)
    have heq_card : seq.card = N := by
      trans (Finset.univ : Finset (Fin N)).card
      · refine Finset.card_bij (fun (s : Fin N × Fin N) _ ↦ s.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun s₁ h₁ s₂ h₂ h ↦ ?_)
          (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        have e₁ : s₁.1 = s₁.2 := (Finset.mem_filter.mp h₁).2
        have e₂ : s₂.1 = s₂.2 := (Finset.mem_filter.mp h₂).2
        exact Prod.ext h (e₁.symm.trans (h.trans e₂))
      · simp
    have hunion : (slt ∪ sgt) ∪ seq = Finset.univ := by
      ext ⟨a, b⟩
      simp only [slt, sgt, seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hd1 : Disjoint slt sgt := Finset.disjoint_left.mpr fun s h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint (slt ∪ sgt) seq := Finset.disjoint_left.mpr fun s h1 h2 ↦ by
      have heq := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · exact (ne_of_lt (Finset.mem_filter.mp h).2) heq
      · exact (ne_of_lt (Finset.mem_filter.mp h).2) heq.symm
    have htot := congr_arg Finset.card hunion
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, ← hswap, heq_card,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    linarith
  have hmul : 2 * ((Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.1 < s.2).card =
      N * (N - 1) := by
    zify [show 1 ≤ N by omega] at hpart ⊢
    linarith
  refine ⟨by omega, ?_⟩
  have hlt : N * (N - 1) < 2 * (2 * N ^ 2 * (N - 1)) := by
    have hpos : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
    have h4 : 1 < 4 * N := by omega
    calc
      N * (N - 1) = 1 * (N * (N - 1)) := (one_mul _).symm
      _ < (4 * N) * (N * (N - 1)) := Nat.mul_lt_mul_of_pos_right h4 hpos
      _ = 2 * (2 * N ^ 2 * (N - 1)) := by ring
  omega

/-! ### 6. Binary encoding of `N = 2^b` qudits into `N b = N log₂ N` qubits (`70060.tex:147`) -/

/-- Recursive binary representation equivalence `Fin (2 ^ b) ≃ (Fin b → Bool)`. -/
def finTwoPowEquivBits : (b : ℕ) → Fin (2 ^ b) ≃ (Fin b → Bool)
  | 0 =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ ⟨0, by norm_num⟩
      left_inv := fun x ↦ Fin.ext (by omega)
      right_inv := fun f ↦ funext fun x ↦ Fin.elim0 x }
  | b + 1 =>
    (finCongr (pow_succ (2 : ℕ) b)).trans <|
      finProdFinEquiv.symm.trans <|
        ((finTwoPowEquivBits b).prodCongr finTwoEquiv).trans <|
          (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ : Fin (b + 1) ↦ Bool)
  where
    finTwoEquiv : Fin 2 ≃ Bool :=
      { toFun := fun x ↦ x.val == 1
        invFun := fun c ↦ if c then 1 else 0
        left_inv := fun x ↦ by fin_cases x <;> rfl
        right_inv := fun c ↦ by cases c <;> rfl }

/-- Binary encoding bijection between configurations of `N = 2^b` `N`-level qudits and bitstrings
on `N · b = N log₂ N` qubits (`70060.tex:147`). -/
def binaryQuditConfigEquiv (b : ℕ) :
    (Fin (2 ^ b) → Fin (2 ^ b)) ≃ (Fin (2 ^ b * b) → Bool) :=
  (Equiv.arrowCongr (Equiv.refl (Fin (2 ^ b))) (finTwoPowEquivBits b)).trans <|
    (Equiv.curry (Fin (2 ^ b)) (Fin b) Bool).symm.trans <|
      Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)

/-- Unitary (linear isometric) identification between the `(2^b)`-qudit TSP Hilbert space and the
`(2^b · b)`-qubit Hilbert space `Cslib.Quantum.Qubits (2 ^ b * b)` (`70060.tex:147`). -/
noncomputable def binaryQuditSpaceEquiv (b : ℕ) :
    QuditTSPSpace (2 ^ b) ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits (2 ^ b * b) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (binaryQuditConfigEquiv b)

/-- Binary encoding preserves the Hilbert-space dimension `(2^b)^{2^b} = 2^{N log₂ N}`
(`70060.tex:147`). -/
theorem finrank_binaryEncodedQubits (b : ℕ) :
    Module.finrank ℂ (Cslib.Quantum.Qubits (2 ^ b * b)) =
      Module.finrank ℂ (QuditTSPSpace (2 ^ b)) ∧
    Module.finrank ℂ (Cslib.Quantum.Qubits (2 ^ b * b)) = 2 ^ (2 ^ b * b) := by
  refine ⟨(binaryQuditSpaceEquiv b).toLinearEquiv.finrank_eq.symm, ?_⟩
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Pulls back a many-qudit Hamiltonian on `N = 2^b` cities to an `(N log₂ N)`-qubit HOBO
Hamiltonian via `binaryQuditConfigEquiv b` (`70060.tex:147`). -/
def binaryEncodeHamiltonian (b : ℕ)
    (H : Matrix (Fin (2 ^ b) → Fin (2 ^ b)) (Fin (2 ^ b) → Fin (2 ^ b)) ℂ) :
    Matrix (Fin (2 ^ b * b) → Bool) (Fin (2 ^ b * b) → Bool) ℂ :=
  H.submatrix (binaryQuditConfigEquiv b).symm (binaryQuditConfigEquiv b).symm

/-- Binary encoding preserves Hermiticity of the Hamiltonian. -/
theorem isHermitian_binaryEncodeHamiltonian (b : ℕ)
    {H : Matrix (Fin (2 ^ b) → Fin (2 ^ b)) (Fin (2 ^ b) → Fin (2 ^ b)) ℂ} (hH : H.IsHermitian) :
    (binaryEncodeHamiltonian b H).IsHermitian :=
  hH.submatrix (binaryQuditConfigEquiv b).symm

/-- Binary encoding preserves Rayleigh quotients under `binaryQuditSpaceEquiv b`. -/
theorem rayleighQuot_binaryEncodeHamiltonian (b : ℕ)
    {H : Matrix (Fin (2 ^ b) → Fin (2 ^ b)) (Fin (2 ^ b) → Fin (2 ^ b)) ℂ} (hH : H.IsHermitian)
    (ψ : QuditTSPSpace (2 ^ b)) :
    PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_binaryEncodeHamiltonian b hH)
        (binaryQuditSpaceEquiv b ψ) =
      PaperLib.Matrix.IsHermitian.rayleighQuot hH ψ := by
  rw [PaperLib.Matrix.IsHermitian.rayleighQuot_def, PaperLib.Matrix.IsHermitian.rayleighQuot_def,
    LinearIsometryEquiv.norm_map]
  congr 2
  rw [PiLp.inner_apply, PiLp.inner_apply,
    ← Equiv.sum_comp (binaryQuditConfigEquiv b) fun z ↦
      ⟪(binaryQuditSpaceEquiv b ψ).ofLp z,
        ((binaryEncodeHamiltonian b H).toEuclideanLin (binaryQuditSpaceEquiv b ψ)).ofLp z⟫_ℂ]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h1 : (binaryQuditSpaceEquiv b ψ).ofLp (binaryQuditConfigEquiv b n) = ψ.ofLp n := by
    simp [binaryQuditSpaceEquiv]
  have h2 : ((binaryEncodeHamiltonian b H).toEuclideanLin (binaryQuditSpaceEquiv b ψ)).ofLp
      (binaryQuditConfigEquiv b n) = (H.toEuclideanLin ψ).ofLp n := by
    simp only [toEuclideanLin_ofLp, binaryEncodeHamiltonian,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp (binaryQuditConfigEquiv b)]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    simp [binaryQuditSpaceEquiv]
  rw [h1, h2]

/-- Binary encoding preserves the exact quantum ground energy (`70060.tex:147`). -/
theorem minEigenval_binaryEncodeHamiltonian (b : ℕ)
    {H : Matrix (Fin (2 ^ b) → Fin (2 ^ b)) (Fin (2 ^ b) → Fin (2 ^ b)) ℂ} (hH : H.IsHermitian) :
    PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_binaryEncodeHamiltonian b hH) =
      PaperLib.Matrix.IsHermitian.minEigenval hH := by
  apply le_antisymm
  · obtain ⟨v, hv1, _, hvq⟩ := PaperLib.Matrix.IsHermitian.exists_unit_eigenvector_minEigenval hH
    have hne : binaryQuditSpaceEquiv b v ≠ 0 := fun h ↦ by
      have := (binaryQuditSpaceEquiv b).norm_map v
      rw [h, norm_zero, hv1] at this
      norm_num at this
    calc
      PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_binaryEncodeHamiltonian b hH)
        ≤ PaperLib.Matrix.IsHermitian.rayleighQuot (isHermitian_binaryEncodeHamiltonian b hH)
            (binaryQuditSpaceEquiv b v) :=
          PaperLib.Matrix.IsHermitian.minEigenval_le_rayleighQuot _ hne
      _ = PaperLib.Matrix.IsHermitian.rayleighQuot hH v :=
          rayleighQuot_binaryEncodeHamiltonian b hH v
      _ = PaperLib.Matrix.IsHermitian.minEigenval hH := hvq
  · obtain ⟨w, hw1, _, hwq⟩ :=
      PaperLib.Matrix.IsHermitian.exists_unit_eigenvector_minEigenval
        (isHermitian_binaryEncodeHamiltonian b hH)
    let v := (binaryQuditSpaceEquiv b).symm w
    have hne : v ≠ 0 := fun h ↦ by
      have := (binaryQuditSpaceEquiv b).symm.norm_map w
      change ‖v‖ = ‖w‖ at this
      rw [h, norm_zero, hw1] at this
      norm_num at this
    calc
      PaperLib.Matrix.IsHermitian.minEigenval hH
        ≤ PaperLib.Matrix.IsHermitian.rayleighQuot hH v :=
          PaperLib.Matrix.IsHermitian.minEigenval_le_rayleighQuot hH hne
      _ = PaperLib.Matrix.IsHermitian.rayleighQuot
            (isHermitian_binaryEncodeHamiltonian b hH) w := by
          simpa [v] using (rayleighQuot_binaryEncodeHamiltonian b hH v).symm
      _ = PaperLib.Matrix.IsHermitian.minEigenval (isHermitian_binaryEncodeHamiltonian b hH) := hwq

/-- Unconditional joint non-vacuity witness on the 4-city (`N = 2^2`) linear TSP (Fig. 1,
`70060.tex:119, 147, 266`): Hilbert-space size drops from `2^16 = 65536` to `4^4 = 2^8 = 256`,
both `diagQuditHamiltonian` and `pairwiseQuditHamiltonian` (as well as their 8-qubit binary
encoding) have exact quantum ground energy `6`, and the 1D ring graph has degree `2` and `4` edges.
-/
theorem manyQudit_fin4_nonvacuity :
    Module.finrank ℂ (QuditTSPSpace 4) = 256 ∧
      Module.finrank ℂ (QubitTSPSpace 4) = 65536 ∧
      Module.finrank ℂ (Cslib.Quantum.Qubits (2 ^ 2 * 2)) = 256 ∧
      PaperLib.Matrix.IsHermitian.minEigenval
        (isHermitian_diagQuditHamiltonian (linearDist 4) 10) = 6 ∧
      PaperLib.Matrix.IsHermitian.minEigenval
        (isHermitian_pairwiseQuditHamiltonian (by norm_num : 2 ≤ 4) (linearDist 4) 10) = 6 ∧
      PaperLib.Matrix.IsHermitian.minEigenval
        (isHermitian_binaryEncodeHamiltonian 2
          (isHermitian_pairwiseQuditHamiltonian (by norm_num : 2 ≤ 2 ^ 2)
            (linearDist (2 ^ 2)) 10)) = 6 := by
  have hopt4 : optTourLength (linearDist 4) = 6 := by rw [optTourLength_linearDist]; norm_num
  refine ⟨by simp, by simp, by simp [finrank_euclideanSpace], ?_, ?_, ?_⟩
  · rw [minEigenval_diagQuditHamiltonian _ (by linarith), hopt4]
  · rw [minEigenval_pairwiseQuditHamiltonian (by norm_num) (M := 0)
      (fun i j ↦ by rw [neg_zero]; exact linearDist_nonneg i j) (by linarith), hopt4]
  · rw [minEigenval_binaryEncodeHamiltonian]
    change PaperLib.Matrix.IsHermitian.minEigenval
      (isHermitian_pairwiseQuditHamiltonian (by norm_num : 2 ≤ 4) (linearDist 4) 10) = 6
    rw [minEigenval_pairwiseQuditHamiltonian (by norm_num) (M := 0)
      (fun i j ↦ by rw [neg_zero]; exact linearDist_nonneg i j) (by linarith), hopt4]

end Papers.arxiv_2102_13298
