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

public import Papers.arxiv_2102_13298.ManyQudit
public import Papers.arxiv_2102_13298.QUBO
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational Monte Carlo, Translational Symmetry, and Neural Quantum States

Appendices A, B, and C (`\label{sec:vmc}`, `\label{sec:nqs}`, `\label{sec:experimentalsetup}`,
`70060.tex:206–280`) of Vargas-Calderón et al. (`arXiv:2102.13298`), formalized under standard Lean
axioms.

## Main definitions

* `Papers.«arxiv-2102.13298».vmcExpectation`, `Papers.«arxiv-2102.13298».bornProb`,
  `Papers.«arxiv-2102.13298».localEnergy`, `Papers.«arxiv-2102.13298».vmcSampleApprox`: the quantum
  Hamiltonian expectation value, Born configuration distribution `P_θ(n)`, local energy estimator,
  and sample-truncated VMC estimator (`\label{eq:vmcalmost}`, `\label{eq:vmcapprox}`,
  `70060.tex:212–224`).
* `Papers.«arxiv-2102.13298».mhAccept`, `Papers.«arxiv-2102.13298».mhTransition`,
  `Papers.«arxiv-2102.13298».swapSites`: Metropolis–Hastings acceptance ratio `min(1,
  |ψ(n')/ψ(n)|²)`, transition matrix, and city-swap tour updates (`70060.tex:231, 272, 279`).
* `Papers.«arxiv-2102.13298».quditShiftOp`, `Papers.«arxiv-2102.13298».shiftPermMatrix`,
  `Papers.«arxiv-2102.13298».blochTourState`,
  `Papers.«arxiv-2102.13298».validQuditEquivValidQubit`: the unitary cyclic translation operator
  `T̂ |n_1,…,n_N⟩ = |n_2,…,n_N,n_1⟩`, Bloch momentum eigenstates, and the shift-equivariant one-hot
  bijection between valid qudit and qubit tours (`70060.tex:248` and fn 4).
* `Papers.«arxiv-2102.13298».RBMParams`, `Papers.«arxiv-2102.13298».RBMParams.psi`,
  `Papers.«arxiv-2102.13298».relu`, `Papers.«arxiv-2102.13298».complexRelu`,
  `Papers.«arxiv-2102.13298».PeriodicCNNParams`,
  `Papers.«arxiv-2102.13298».PeriodicCNNParams.wavefunction`: the complex-valued Restricted
  Boltzmann Machine (RBM) and 1D periodic-padding Convolutional Neural Network (CNN) neural quantum
  states (`70060.tex:251–260`).

## Main results

* `Papers.«arxiv-2102.13298».re_vmcExpectation_eq_rayleighQuot`,
  `Papers.«arxiv-2102.13298».minEigenval_le_re_vmcExpectation`,
  `Papers.«arxiv-2102.13298».vmcExpectation_eq_sum_bornProb_localEnergy`,
  `Papers.«arxiv-2102.13298».norm_vmcExpectation_sub_vmcSampleApprox_le`,
  `Papers.«arxiv-2102.13298».vmcSampleApprox_eq_of_sum_bornProb_eq_one`: variational principle,
  exact local-energy factorization Eq. (6), and sample-truncation error bound Eq. (7)
  (`70060.tex:212–224`).
* `Papers.«arxiv-2102.13298».mhTransition_detailedBalance`,
  `Papers.«arxiv-2102.13298».mhTransition_stationary`,
  `Papers.«arxiv-2102.13298».isValidTour_swapSites`: Metropolis–Hastings detailed balance,
  stationarity of the Born distribution `P_θ`, and preservation of valid tours under city swaps
  (`70060.tex:231, 272, 279`).
* `Papers.«arxiv-2102.13298».commute_shift_diagQuditHamiltonian`,
  `Papers.«arxiv-2102.13298».commute_shift_literalQuditHamiltonian`,
  `Papers.«arxiv-2102.13298».commute_shift_ringQuditHamiltonian`,
  `Papers.«arxiv-2102.13298».commute_shift_pairwiseQuditHamiltonian`,
  `Papers.«arxiv-2102.13298».quditShiftOp_blochTourState`,
  `Papers.«arxiv-2102.13298».validQuditEquivValidQubit_shift_and_energy`: exact translational
  symmetry of all four many-qudit TSP Hamiltonians, simultaneous Bloch eigenstates, and shift- and
  energy-preserving one-hot bijection (`70060.tex:248`).
* `Papers.«arxiv-2102.13298».rbm_psi_eq_sum_hidden`,
  `Papers.«arxiv-2102.13298».quditShiftOp_cnn_wavefunction`: exact hidden-spin marginalization for
  the RBM wavefunction and strict translational invariance `T̂ |Ψ_CNN⟩ = |Ψ_CNN⟩` of the periodic
  CNN neural quantum state (`70060.tex:248, 253, 257–260`).
-/

public section

open PaperLib PaperLib.Optimization
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2102_13298

/-! ### 1. Appendix A: Variational Monte Carlo and Metropolis–Hastings (`70060.tex:206–232`) -/

section VMC

variable {X : Type*} [Fintype X]

/-- Quantum Hamiltonian expectation value
`⟨Ĥ⟩_ψ = (∑_{n, n'} ψ*(n) ⟨n|Ĥ|n'⟩ ψ(n')) / (∑_n |ψ(n)|²)` (`70060.tex:213`). -/
noncomputable def vmcExpectation (H : Matrix X X ℂ) (ψ : EuclideanSpace ℂ X) : ℂ :=
  (∑ n : X, ∑ n' : X, conj (ψ.ofLp n) * H n n' * ψ.ofLp n') /
    ((∑ n : X, ‖ψ.ofLp n‖ ^ 2 : ℝ) : ℂ)

/-- Born configuration probability `P_θ(n) = |ψ_θ(n)|² / ∑_m |ψ_θ(m)|²` (`70060.tex:220`). -/
noncomputable def bornProb (ψ : EuclideanSpace ℂ X) (n : X) : ℝ :=
  ‖ψ.ofLp n‖ ^ 2 / ∑ m : X, ‖ψ.ofLp m‖ ^ 2

/-- Local energy `f_θ(Ĥ, n) = ∑_{n'} ⟨n|Ĥ|n'⟩ ψ_θ(n') / ψ_θ(n)` (`70060.tex:218–220`). -/
noncomputable def localEnergy (H : Matrix X X ℂ) (ψ : EuclideanSpace ℂ X) (n : X) : ℂ :=
  ∑ n' : X, H n n' * (ψ.ofLp n' / ψ.ofLp n)

/-- Sample-truncated VMC expectation estimator
`∑_{n ∈ M} ∑_{n'} P_θ(n) ⟨n|Ĥ|n'⟩ ψ_θ(n') / ψ_θ(n)` (`\label{eq:vmcapprox}`, `70060.tex:222`). -/
noncomputable def vmcSampleApprox (H : Matrix X X ℂ) (ψ : EuclideanSpace ℂ X) (M : Finset X) : ℂ :=
  ∑ n ∈ M, ∑ n' : X, (bornProb ψ n : ℂ) * H n n' * (ψ.ofLp n' / ψ.ofLp n)

/-- Born probabilities are nonnegative. -/
theorem bornProb_nonneg (ψ : EuclideanSpace ℂ X) (n : X) : 0 ≤ bornProb ψ n :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Born probabilities sum to `1` for every nonzero wavefunction `ψ ≠ 0`. -/
theorem sum_bornProb {ψ : EuclideanSpace ℂ X} (hψ : ψ ≠ 0) :
    ∑ n : X, bornProb ψ n = 1 := by
  unfold bornProb
  rw [← Finset.sum_div]
  refine div_self ?_
  rw [← EuclideanSpace.norm_sq_eq]
  exact ne_of_gt (pow_pos (norm_pos_iff.mpr hψ) 2)

/-- The sample probability mass `∑_{n ∈ M} P_θ(n)` matches `Cslib.Quantum.measureProb ψ M / ‖ψ‖²`
and lies in `[0, 1]`. -/
theorem sum_bornProb_eq_measureProb (ψ : EuclideanSpace ℂ X) (M : Finset X) :
    ∑ n ∈ M, bornProb ψ n = Cslib.Quantum.measureProb ψ M / ‖ψ‖ ^ 2 ∧
      ∑ n ∈ M, bornProb ψ n ≤ 1 := by
  have heq : ∑ n ∈ M, bornProb ψ n = Cslib.Quantum.measureProb ψ M / ‖ψ‖ ^ 2 := by
    unfold bornProb Cslib.Quantum.measureProb
    rw [← Finset.sum_div, EuclideanSpace.norm_sq_eq]
  refine ⟨heq, ?_⟩
  by_cases hψ : ψ = 0
  · subst hψ; simp [bornProb]
  · calc
      ∑ n ∈ M, bornProb ψ n ≤ ∑ n : X, bornProb ψ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M)
          fun n _ _ ↦ bornProb_nonneg ψ n
      _ = 1 := sum_bornProb hψ

/-- The real part of `vmcExpectation H ψ` equals the canonical Hermitian Rayleigh quotient
`PaperLib.Matrix.IsHermitian.rayleighQuot hH ψ` (`70060.tex:211–214`). -/
theorem re_vmcExpectation_eq_rayleighQuot [DecidableEq X] {H : Matrix X X ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ X) :
    (vmcExpectation H ψ).re = PaperLib.Matrix.IsHermitian.rayleighQuot hH ψ := by
  rw [vmcExpectation, PaperLib.Matrix.IsHermitian.rayleighQuot_def, ← EuclideanSpace.norm_sq_eq,
    Complex.div_ofReal_re]
  congr 1
  change _ = (⟪ψ, H.toEuclideanLin ψ⟫_ℂ).re
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have happ : (H.toEuclideanLin ψ).ofLp n = ∑ n' : X, H n n' * ψ.ofLp n' := rfl
  rw [happ, RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n' _ ↦ by ring

/-- **Variational principle** (`70060.tex:211–214`): for every Hermitian Hamiltonian `H` on a
nonempty finite configuration space and every nonzero variational wavefunction `ψ`, the ground
energy lower-bounds `(vmcExpectation H ψ).re`. -/
theorem minEigenval_le_re_vmcExpectation [DecidableEq X] [Nonempty X] {H : Matrix X X ℂ}
    (hH : H.IsHermitian) {ψ : EuclideanSpace ℂ X} (hψ : ψ ≠ 0) :
    PaperLib.Matrix.IsHermitian.minEigenval hH ≤ (vmcExpectation H ψ).re := by
  rw [re_vmcExpectation_eq_rayleighQuot hH ψ]
  exact PaperLib.Matrix.IsHermitian.minEigenval_le_rayleighQuot hH hψ

/-- **VMC local-energy factorization** (`\label{eq:vmcalmost}`, `70060.tex:218–220`):
`⟨Ĥ⟩_ψ = ∑_n P_θ(n) f_θ(Ĥ, n)` holds identically for every wavefunction `ψ`. -/
theorem vmcExpectation_eq_sum_bornProb_localEnergy (H : Matrix X X ℂ) (ψ : EuclideanSpace ℂ X) :
    vmcExpectation H ψ = ∑ n : X, (bornProb ψ n : ℂ) * localEnergy H ψ n := by
  unfold vmcExpectation bornProb localEnergy
  simp_rw [Complex.ofReal_div, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  by_cases hn : ψ.ofLp n = 0
  · simp [hn]
  · have hnorm : ((‖ψ.ofLp n‖ ^ 2 : ℝ) : ℂ) = conj (ψ.ofLp n) * ψ.ofLp n := by
      rw [mul_comm, Complex.mul_conj']
      push_cast
      rfl
    rw [hnorm]
    field_simp [hn]

/-- **Sample-truncated VMC error bound** (`\label{eq:vmcapprox}`, `70060.tex:222–224`): for any
nonzero wavefunction `ψ`, sample `M ⊆ X`, and local-energy bound `‖f_θ(Ĥ, n)‖ ≤ C` outside `M`,
`‖⟨Ĥ⟩_ψ - ∑_{n ∈ M} P_θ(n) f_θ(Ĥ, n)‖ ≤ (1 - ∑_{n ∈ M} P_θ(n)) · C`. -/
theorem norm_vmcExpectation_sub_vmcSampleApprox_le (H : Matrix X X ℂ)
    {ψ : EuclideanSpace ℂ X} (hψ : ψ ≠ 0) (M : Finset X) {C : ℝ}
    (hC : ∀ n, n ∉ M → ‖localEnergy H ψ n‖ ≤ C) :
    ‖vmcExpectation H ψ - vmcSampleApprox H ψ M‖ ≤ (1 - ∑ n ∈ M, bornProb ψ n) * C := by
  classical
  have hM : vmcSampleApprox H ψ M = ∑ n ∈ M, (bornProb ψ n : ℂ) * localEnergy H ψ n := by
    unfold vmcSampleApprox localEnergy
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n' _ ↦ by ring
  have hdiff :
      vmcExpectation H ψ - vmcSampleApprox H ψ M =
        ∑ n ∈ Mᶜ, (bornProb ψ n : ℂ) * localEnergy H ψ n := by
    rw [vmcExpectation_eq_sum_bornProb_localEnergy, hM,
      ← Finset.sum_add_sum_compl M fun n ↦ (bornProb ψ n : ℂ) * localEnergy H ψ n]
    ring
  have hcompl_prob : ∑ n ∈ Mᶜ, bornProb ψ n = 1 - ∑ n ∈ M, bornProb ψ n := by
    have := Finset.sum_add_sum_compl M (bornProb ψ)
    rw [sum_bornProb hψ] at this
    linarith
  rw [hdiff, ← hcompl_prob, Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n hn ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bornProb_nonneg ψ n)]
  exact mul_le_mul_of_nonneg_left (hC n (Finset.mem_compl.mp hn)) (bornProb_nonneg ψ n)

/-- When a sample `M` captures full Born probability mass `∑_{n ∈ M} P_θ(n) = 1`, the truncated VMC
estimator Eq. (7) recovers the exact expectation value `⟨Ĥ⟩_ψ` (`70060.tex:222–224`). -/
theorem vmcSampleApprox_eq_of_sum_bornProb_eq_one (H : Matrix X X ℂ)
    {ψ : EuclideanSpace ℂ X} (hψ : ψ ≠ 0) {M : Finset X} (hM : ∑ n ∈ M, bornProb ψ n = 1) :
    vmcSampleApprox H ψ M = vmcExpectation H ψ := by
  have hne : (Finset.univ : Finset X).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    exact hψ (by ext n; exact absurd (he ▸ Finset.mem_univ n) (Finset.notMem_empty n))
  let C : ℝ := Finset.univ.sup' hne fun n ↦ ‖localEnergy H ψ n‖
  have hle := norm_vmcExpectation_sub_vmcSampleApprox_le H hψ M
    (C := C) fun n _ ↦ Finset.le_sup' (fun m ↦ ‖localEnergy H ψ m‖) (Finset.mem_univ n)
  rw [hM, sub_self, zero_mul] at hle
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm

/-- Metropolis–Hastings acceptance probability `min(1, |ψ_θ(n') / ψ_θ(n)|²)` for proposing `n'`
from `n` (`70060.tex:231`). -/
noncomputable def mhAccept (ψ : EuclideanSpace ℂ X) (n n' : X) : ℝ :=
  if ψ.ofLp n = 0 then 1 else min 1 (‖ψ.ofLp n' / ψ.ofLp n‖ ^ 2)

/-- Metropolis–Hastings Markov transition matrix for proposal kernel `q` and target wavefunction
`ψ` (`70060.tex:231`). -/
noncomputable def mhTransition [DecidableEq X] (q : Matrix X X ℝ) (ψ : EuclideanSpace ℂ X) :
    Matrix X X ℝ :=
  Matrix.of fun n n' ↦
    if n = n' then
      1 - ∑ m ∈ Finset.univ.erase n, q n m * mhAccept ψ n m
    else
      q n n' * mhAccept ψ n n'

/-- **Metropolis–Hastings detailed balance** (`70060.tex:231`): for every symmetric proposal kernel
`q` (`q_{n,n'} = q_{n',n}`), the transition matrix `mhTransition q ψ` satisfies
`P_θ(n) K(n, n') = P_θ(n') K(n', n)`. -/
theorem mhTransition_detailedBalance [DecidableEq X] {q : Matrix X X ℝ} (hq : q.IsSymm)
    (ψ : EuclideanSpace ℂ X) (n n' : X) :
    bornProb ψ n * mhTransition q ψ n n' = bornProb ψ n' * mhTransition q ψ n' n := by
  by_cases hnn : n = n'
  · subst hnn; rfl
  · simp only [mhTransition, Matrix.of_apply, hnn, Ne.symm hnn, ↓reduceIte, bornProb, mhAccept]
    have hqsym : q n' n = q n n' := hq.apply n n'
    rw [hqsym]
    set Z := ∑ m : X, ‖ψ.ofLp m‖ ^ 2
    by_cases hn : ψ.ofLp n = 0
    · by_cases hn' : ψ.ofLp n' = 0
      · simp [hn, hn']
      · simp [hn, hn']
    · by_cases hn' : ψ.ofLp n' = 0
      · simp [hn, hn']
      · have hpos_n : 0 < ‖ψ.ofLp n‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) 2
        have hpos_n' : 0 < ‖ψ.ofLp n'‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn') 2
        simp only [hn, hn', ↓reduceIte, norm_div, div_pow]
        have h1 : ‖ψ.ofLp n‖ ^ 2 * min 1 (‖ψ.ofLp n'‖ ^ 2 / ‖ψ.ofLp n‖ ^ 2) =
            min (‖ψ.ofLp n‖ ^ 2) (‖ψ.ofLp n'‖ ^ 2) := by
          rw [mul_min_of_nonneg _ _ (le_of_lt hpos_n), mul_one,
            mul_div_cancel₀ _ (ne_of_gt hpos_n)]
        have h2 : ‖ψ.ofLp n'‖ ^ 2 * min 1 (‖ψ.ofLp n‖ ^ 2 / ‖ψ.ofLp n'‖ ^ 2) =
            min (‖ψ.ofLp n‖ ^ 2) (‖ψ.ofLp n'‖ ^ 2) := by
          rw [mul_min_of_nonneg _ _ (le_of_lt hpos_n'), mul_one,
            mul_div_cancel₀ _ (ne_of_gt hpos_n'), min_comm]
        calc
          ‖ψ.ofLp n‖ ^ 2 / Z * (q n n' * min 1 (‖ψ.ofLp n'‖ ^ 2 / ‖ψ.ofLp n‖ ^ 2))
            = q n n' * (‖ψ.ofLp n‖ ^ 2 * min 1 (‖ψ.ofLp n'‖ ^ 2 / ‖ψ.ofLp n‖ ^ 2)) / Z := by ring
          _ = q n n' * (‖ψ.ofLp n'‖ ^ 2 * min 1 (‖ψ.ofLp n‖ ^ 2 / ‖ψ.ofLp n'‖ ^ 2)) / Z := by
            rw [h1, h2]
          _ = ‖ψ.ofLp n'‖ ^ 2 / Z * (q n n' * min 1 (‖ψ.ofLp n‖ ^ 2 / ‖ψ.ofLp n'‖ ^ 2)) := by ring

/-- **Row-stochasticity and Born stationarity of Metropolis–Hastings** (`70060.tex:231`): for every
symmetric row-stochastic proposal matrix `q`, `mhTransition q ψ` has nonnegative entries summing to
`1` along each row and leaves the Born probability distribution `bornProb ψ` invariant. -/
theorem mhTransition_stationary [DecidableEq X] {q : Matrix X X ℝ} (hq_symm : q.IsSymm)
    (hq_nn : ∀ n n', 0 ≤ q n n') (hq_row : ∀ n, ∑ n', q n n' = 1) (ψ : EuclideanSpace ℂ X) :
    (∀ n n', 0 ≤ mhTransition q ψ n n') ∧
      (∀ n, ∑ n', mhTransition q ψ n n' = 1) ∧
      ∀ n', ∑ n, bornProb ψ n * mhTransition q ψ n n' = bornProb ψ n' := by
  have hacc_nn : ∀ n n', 0 ≤ mhAccept ψ n n' := fun n n' ↦ by
    unfold mhAccept
    split_ifs
    · norm_num
    · exact le_min (by norm_num) (sq_nonneg _)
  have hacc_le : ∀ n n', mhAccept ψ n n' ≤ 1 := fun n n' ↦ by
    unfold mhAccept
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hrow : ∀ n, ∑ n', mhTransition q ψ n n' = 1 := fun n ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
    have hoff : ∑ m ∈ Finset.univ.erase n, mhTransition q ψ n m =
        ∑ m ∈ Finset.univ.erase n, q n m * mhAccept ψ n m :=
      Finset.sum_congr rfl fun m hm ↦ by
        simp [mhTransition, (Finset.ne_of_mem_erase hm).symm]
    rw [hoff]
    simp [mhTransition]
  refine ⟨fun n n' ↦ ?_, hrow, fun n' ↦ ?_⟩
  · by_cases hnn : n = n'
    · subst hnn
      simp only [mhTransition, Matrix.of_apply, ↓reduceIte, sub_nonneg]
      calc
        ∑ m ∈ Finset.univ.erase n, q n m * mhAccept ψ n m
          ≤ ∑ m ∈ Finset.univ.erase n, q n m * 1 :=
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hacc_le n m) (hq_nn n m)
        _ ≤ ∑ m : X, q n m := by
            simp only [mul_one]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset n Finset.univ)
              fun m _ _ ↦ hq_nn n m
        _ = 1 := hq_row n
    · simp only [mhTransition, Matrix.of_apply, hnn, ↓reduceIte]
      exact mul_nonneg (hq_nn n n') (hacc_nn n n')
  · simp_rw [mhTransition_detailedBalance hq_symm ψ _ n', ← Finset.mul_sum, hrow n', mul_one]

/-- City-swap Metropolis–Hastings update rule swapping occupations at sites `i` and `j`
(`70060.tex:272, 279`). -/
def swapSites {N : ℕ} (i j : Fin N) (n : Fin N → Fin N) : Fin N → Fin N :=
  n ∘ Equiv.swap i j

/-- Each city-swap proposal is a symmetric involution and strictly preserves the valid-tour space
(`70060.tex:272, 279`). -/
theorem isValidTour_swapSites {N : ℕ} (i j : Fin N) (n : Fin N → Fin N) :
    swapSites i j (swapSites i j n) = n ∧ (IsValidTour (swapSites i j n) ↔ IsValidTour n) := by
  refine ⟨by ext k; simp [swapSites], ?_⟩
  refine ⟨fun h ↦ ?_,
    fun h ↦ IsValidTour.of_bijective (h.bijective.comp (Equiv.swap i j).bijective)⟩
  have hinv : n = swapSites i j (swapSites i j n) := by ext k; simp [swapSites]
  rw [hinv]
  exact IsValidTour.of_bijective (h.bijective.comp (Equiv.swap i j).bijective)

end VMC

/-! ### 2. Appendix B: Translational symmetry `T̂` and one-hot bijection (`70060.tex:248`) -/

/-- The cyclic translation permutation on `N`-qudit configurations mapping `(n_1, n_2, …, n_N)` to
`(n_2, …, n_N, n_1)` (`70060.tex:248`). -/
def cyclicShiftEquiv (N : ℕ) [NeZero N] : Equiv.Perm (Fin N → Fin N) where
  toFun := cyclicShift
  invFun n k := n (prevPos k)
  left_inv n := funext fun k ↦ by simp [cyclicShift_apply]
  right_inv n := funext fun k ↦ by simp [cyclicShift_apply]

@[simp]
theorem cyclicShiftEquiv_apply {N : ℕ} [NeZero N] (n : Fin N → Fin N) :
    cyclicShiftEquiv N n = cyclicShift n := by
  rfl

/-- Unitary cyclic-shift operator `T̂` on `QuditTSPSpace N` satisfying
`T̂ |n_1, n_2, …, n_N⟩ = |n_2, …, n_N, n_1⟩` (`70060.tex:248`). -/
noncomputable def quditShiftOp (N : ℕ) [NeZero N] :
    QuditTSPSpace N ≃ₗᵢ[ℂ] QuditTSPSpace N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cyclicShiftEquiv N)

/-- Action of `quditShiftOp N` on computational basis states: `T̂ |n⟩ = |cyclicShift n⟩`
(`70060.tex:248`). -/
@[simp]
theorem quditShiftOp_ket {N : ℕ} [NeZero N] (n : Fin N → Fin N) :
    quditShiftOp N (Cslib.Quantum.ket n) = Cslib.Quantum.ket (cyclicShift n) := by
  ext m
  change (Cslib.Quantum.ket n).ofLp ((cyclicShiftEquiv N).symm m) =
    (Cslib.Quantum.ket (cyclicShift n)).ofLp m
  simp only [Cslib.Quantum.ket_apply]
  have heq : (cyclicShiftEquiv N).symm m = n ↔ m = cyclicShift n :=
    ⟨fun h ↦ by rw [← h]; exact (Equiv.apply_symm_apply (cyclicShiftEquiv N) m).symm,
     fun h ↦ by rw [h]; exact Equiv.symm_apply_apply (cyclicShiftEquiv N) n⟩
  simp [heq]

/-- Matrix representation of the unitary cyclic-shift operator `T̂` on `QuditTSPSpace N`. -/
def shiftPermMatrix (N : ℕ) [NeZero N] : Matrix (Fin N → Fin N) (Fin N → Fin N) ℂ :=
  Matrix.of fun m n ↦ if m = cyclicShift n then 1 else 0

/-- `shiftPermMatrix N` implements `quditShiftOp N` and is unitary (`T̂ T̂ᴴ = T̂ᴴ T̂ = 1`). -/
theorem shiftPermMatrix_unitary (N : ℕ) [NeZero N] :
    (∀ ψ : QuditTSPSpace N, (shiftPermMatrix N).toEuclideanLin ψ = quditShiftOp N ψ) ∧
      shiftPermMatrix N * (shiftPermMatrix N)ᴴ = 1 ∧
      (shiftPermMatrix N)ᴴ * shiftPermMatrix N = 1 := by
  have hiff : ∀ m n : Fin N → Fin N, m = cyclicShift n ↔ (cyclicShiftEquiv N).symm m = n :=
    fun m n ↦ ⟨fun h ↦ by rw [h]; exact (Equiv.symm_apply_apply (cyclicShiftEquiv N) n),
      fun h ↦ by rw [← h]; exact (Equiv.apply_symm_apply (cyclicShiftEquiv N) m).symm⟩
  refine ⟨fun ψ ↦ ?_, ?_, ?_⟩
  · ext m
    change ∑ n, shiftPermMatrix N m n * ψ.ofLp n = (quditShiftOp N ψ).ofLp m
    simp only [shiftPermMatrix, Matrix.of_apply, hiff, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  · ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftPermMatrix, Matrix.of_apply,
      apply_ite star, star_one, star_zero, hiff, Matrix.one_apply]
    rw [Finset.sum_eq_single ((cyclicShiftEquiv N).symm a)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : (cyclicShiftEquiv N).symm b ≠ (cyclicShiftEquiv N).symm a :=
          fun h ↦ hab ((cyclicShiftEquiv N).symm.injective h.symm)
        simp [hab, hne]
    · intro c _ hca; simp [hca.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftPermMatrix, Matrix.of_apply,
      apply_ite star, star_one, star_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single (cyclicShift a)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : cyclicShift a ≠ cyclicShift b :=
          fun h ↦ hab ((cyclicShiftEquiv N).injective h)
        simp [hab, hne]
    · intro c _ hca; simp [hca]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma commute_shiftPermMatrix_iff {N : ℕ} [NeZero N]
    (H : Matrix (Fin N → Fin N) (Fin N → Fin N) ℂ) :
    Commute (shiftPermMatrix N) H ↔
      ∀ a b : Fin N → Fin N, H (cyclicShift a) (cyclicShift b) = H a b := by
  have hiff : ∀ m n : Fin N → Fin N, m = cyclicShift n ↔ (cyclicShiftEquiv N).symm m = n :=
    fun m n ↦ ⟨fun h ↦ by rw [h]; exact Equiv.symm_apply_apply (cyclicShiftEquiv N) n,
      fun h ↦ by rw [← h]; exact (Equiv.apply_symm_apply (cyclicShiftEquiv N) m).symm⟩
  have hlhs : ∀ m b, (shiftPermMatrix N * H) m b = H ((cyclicShiftEquiv N).symm m) b := by
    intro m b
    simp [Matrix.mul_apply, shiftPermMatrix, hiff]
  have hrhs : ∀ m b, (H * shiftPermMatrix N) m b = H m (cyclicShift b) := by
    intro m b
    simp [Matrix.mul_apply, shiftPermMatrix]
  rw [Commute, SemiconjBy, ← Matrix.ext_iff]
  simp_rw [hlhs, hrhs]
  constructor
  · intro h a b
    have ha := (h (cyclicShift a) b).symm
    have hsym : (cyclicShiftEquiv N).symm (cyclicShift a) = a :=
      Equiv.symm_apply_apply (cyclicShiftEquiv N) a
    rwa [hsym] at ha
  · intro h m b
    have hm := (h ((cyclicShiftEquiv N).symm m) b).symm
    have happ : cyclicShift ((cyclicShiftEquiv N).symm m) = m :=
      Equiv.apply_symm_apply (cyclicShiftEquiv N) m
    rwa [happ] at hm

/-- The diagonal Eq. (2) many-qudit Hamiltonian commutes with cyclic translation `T̂`. -/
theorem commute_shift_diagQuditHamiltonian {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (p : ℝ) : Commute (shiftPermMatrix N) (diagQuditHamiltonian d p) :=
  (commute_shiftPermMatrix_iff _).mpr (diagQuditHamiltonian_cyclicShift d p)

/-- The literal Eq. (2) many-qudit Hamiltonian commutes with cyclic translation `T̂`. -/
theorem commute_shift_literalQuditHamiltonian {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (p : ℝ) : Commute (shiftPermMatrix N) (literalQuditHamiltonian d p) :=
  (commute_shiftPermMatrix_iff _).mpr (literalQuditHamiltonian_cyclicShift d p)

/-- The literal Eq. (4) two-qudit ring Hamiltonian commutes with cyclic translation `T̂`. -/
theorem commute_shift_ringQuditHamiltonian {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (d : Matrix (Fin N) (Fin N) ℝ) (p' : ℝ) :
    Commute (shiftPermMatrix N) (ringQuditHamiltonian hN d p') :=
  (commute_shiftPermMatrix_iff _).mpr (ringQuditHamiltonian_cyclicShift hN d p')

/-- The repaired pairwise two-qudit Hamiltonian commutes with cyclic translation `T̂`. -/
theorem commute_shift_pairwiseQuditHamiltonian {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (d : Matrix (Fin N) (Fin N) ℝ) (p' : ℝ) :
    Commute (shiftPermMatrix N) (pairwiseQuditHamiltonian hN d p') := by
  rw [commute_shiftPermMatrix_iff]
  intro a b
  rw [pairwiseQuditHamiltonian_eq_diagHamiltonian]
  have hcol : collisionCount (cyclicShift a) = collisionCount a := by
    have hdouble : ∀ x : Fin N → Fin N,
        2 * collisionCount x =
          ((Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.1 ≠ s.2 ∧
            x s.1 = x s.2).card := by
      intro x
      let slt := (Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.1 < s.2 ∧ x s.1 = x s.2
      let sgt := (Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.2 < s.1 ∧ x s.1 = x s.2
      have hbij : slt.card = sgt.card :=
        Finset.card_bij (fun s _ ↦ s.swap)
          (fun s hs ↦ by
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2.symm⟩)
          (fun _ _ _ _ h ↦ Prod.swap_injective h)
          (fun s hs ↦ by
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
            exact ⟨s.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2.symm⟩,
              Prod.swap_swap s⟩)
      have hunion : slt ∪ sgt =
          (Finset.univ : Finset (Fin N × Fin N)).filter fun s ↦ s.1 ≠ s.2 ∧ x s.1 = x s.2 := by
        ext ⟨i, j⟩
        simp only [slt, sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          ne_iff_lt_or_gt]
        tauto
      have hdisj : Disjoint slt sgt := Finset.disjoint_left.mpr fun s h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hbij, collisionCount_eq_card]
      change 2 * slt.card = slt.card + slt.card
      ring
    have hneq_card :
        ((Finset.univ : Finset (Fin N × Fin N)).filter
            fun s ↦ s.1 ≠ s.2 ∧ cyclicShift a s.1 = cyclicShift a s.2).card =
          ((Finset.univ : Finset (Fin N × Fin N)).filter
            fun s ↦ s.1 ≠ s.2 ∧ a s.1 = a s.2).card :=
      Finset.card_bij (fun s _ ↦ (nextPos s.1, nextPos s.2))
        (fun s hs ↦ by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
          rw [cyclicShift_apply, cyclicShift_apply] at h2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun he ↦ h1 (by simpa using congr_arg prevPos he), h2⟩)
        (fun s₁ _ s₂ _ h ↦ Prod.ext
          (by simpa using congr_arg prevPos (congr_arg Prod.fst h))
          (by simpa using congr_arg prevPos (congr_arg Prod.snd h)))
        (fun s hs ↦ by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
          refine ⟨(prevPos s.1, prevPos s.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun he ↦ h1 (by simpa using congr_arg nextPos he), ?_⟩, by simp⟩
          simpa [cyclicShift_apply] using h2)
    have : 2 * collisionCount (cyclicShift a) = 2 * collisionCount a := by
      rw [hdouble, hdouble, hneq_card]
    omega
  by_cases hab : a = b
  · subst hab; simp [hcol]
  · have hab' : cyclicShift a ≠ cyclicShift b := fun h ↦ hab ((cyclicShiftEquiv N).injective h)
    simp [diagHamiltonian_apply_ne _ hab, diagHamiltonian_apply_ne _ hab']

/-- Bloch translational-momentum superposition
`|n; m⟩ = ∑_{r=0}^{N-1} exp(2 π i m r / N) |cyclicShiftBy r n⟩` (`70060.tex:248`). -/
noncomputable def blochTourState {N : ℕ} [NeZero N] (m : ℤ) (n : Fin N → Fin N) :
    QuditTSPSpace N :=
  ∑ r : Fin N,
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (r.val : ℂ) / (N : ℂ)) •
      Cslib.Quantum.ket (cyclicShiftBy r n)

/-- Every Bloch state `blochTourState m π` of a valid tour `π` is a simultaneous eigenstate of `T̂`
(with phase eigenvalue `e^{i d}`, `d = -2 π m / N`, `70060.tex:248`) and of `diagQuditHamiltonian d
p` (with tour-length eigenvalue `tourLength d π`). -/
theorem quditShiftOp_blochTourState {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) (p : ℝ)
    (m : ℤ) (π : Equiv.Perm (Fin N)) :
    quditShiftOp N (blochTourState m (⇑π)) =
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))) • blochTourState m (⇑π) ∧
      (diagQuditHamiltonian d p).toEuclideanLin (blochTourState m (⇑π)) =
        (tourLength d π : ℂ) • blochTourState m (⇑π) := by
  have hpos : 0 < N := NeZero.pos N
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  refine ⟨?_, ?_⟩
  · unfold blochTourState
    rw [map_sum, Finset.smul_sum]
    simp_rw [map_smul, quditShiftOp_ket, cyclicShift_cyclicShiftBy]
    rw [← Equiv.sum_comp (nextPosEquiv N) fun r ↦
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))) •
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (r.val : ℂ) / (N : ℂ)) •
          Cslib.Quantum.ket (cyclicShiftBy r (⇑π))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [nextPosEquiv_apply, smul_smul, ← Complex.exp_add]
    congr 1
    by_cases hlt : r.val + 1 < N
    · congr 1
      simp only [val_nextPos_of_lt hlt, Nat.cast_add, Nat.cast_one]
      field_simp [hN0]; ring
    · have hkeq : r.val + 1 = N := by omega
      simp only [val_nextPos_of_eq hkeq, Nat.cast_zero, mul_zero, zero_div, add_zero]
      have harg :
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (r.val : ℂ) / (N : ℂ) =
            -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (N : ℂ)) +
              (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hr : (r.val : ℂ) = (N : ℂ) - 1 := by
          have : (r.val : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hkeq
          linear_combination this
        rw [hr]
        field_simp [hN0]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · unfold blochTourState
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, smul_comm]
    congr 1
    rw [diagQuditHamiltonian_toEuclideanLin_ket_valid d p
        ((isValidTour_cyclicShiftBy r (⇑π)).mpr (isValidTour_perm π)),
      tourLength_cyclicShiftBy]

private lemma permOneHot_entry {N : ℕ} (π : Equiv.Perm (Fin N)) (i α : Fin N) :
    permOneHot π i α = decide (π α = i) := by
  have hb := boolBit_permOneHot (R := ℕ) π i α
  cases h : permOneHot π i α <;> rw [h] at hb <;> by_cases hπ : π α = i <;> simp [hπ] at hb ⊢

/-- **One-hot valid-tour bijection** (`70060.tex:248` fn 4): explicit one-to-one correspondence
between valid tours in the many-qudit representation and valid assignment configurations in the
qubit/QUBO representation via one-hot encoding. -/
noncomputable def validQuditEquivValidQubit (N : ℕ) :
    {n : Fin N → Fin N // IsValidTour n} ≃
      {z : Matrix (Fin N) (Fin N) Bool // IsAssignmentMatrix z} :=
  { toFun := fun x ↦
      ⟨permOneHot (Equiv.ofBijective x.1 x.2.bijective),
        isAssignmentMatrix_permOneHot (Equiv.ofBijective x.1 x.2.bijective)⟩
    invFun := fun y ↦
      ⟨⇑((isAssignmentMatrix_iff_existsUnique_perm y.1).mp y.2).choose,
        isValidTour_perm ((isAssignmentMatrix_iff_existsUnique_perm y.1).mp y.2).choose⟩
    left_inv := fun x ↦ Subtype.ext <| funext fun k ↦ by
      let π := Equiv.ofBijective x.1 x.2.bijective
      have hspec :=
        ((isAssignmentMatrix_iff_existsUnique_perm (permOneHot π)).mp
          (isAssignmentMatrix_permOneHot π)).choose_spec
      have heq :
          ((isAssignmentMatrix_iff_existsUnique_perm (permOneHot π)).mp
            (isAssignmentMatrix_permOneHot π)).choose = π :=
        (hspec.2 π rfl).symm
      exact Equiv.congr_fun heq k
    right_inv := fun y ↦ Subtype.ext <| by
      dsimp only
      let π := ((isAssignmentMatrix_iff_existsUnique_perm y.1).mp y.2).choose
      have hπ : y.1 = permOneHot π :=
        ((isAssignmentMatrix_iff_existsUnique_perm y.1).mp y.2).choose_spec.1
      have hob : Equiv.ofBijective (⇑π) (isValidTour_perm π).bijective = π := by ext k; rfl
      rw [hob, ← hπ] }

/-- The one-hot bijection preserves closed tour energy identically and intertwines qudit cyclic
translation `cyclicShift` with qubit column cyclic shift `(i, α) ↦ (i, nextPos α)`
(`70060.tex:248` fn 4). -/
theorem validQuditEquivValidQubit_shift_and_energy {N : ℕ} [NeZero N]
    (d : Matrix (Fin N) (Fin N) ℝ) (lam p : ℝ) (x : {n : Fin N → Fin N // IsValidTour n}) :
    (validQuditEquivValidQubit N x).1 = Matrix.of (fun i α ↦ decide (x.1 α = i)) ∧
      (tspQUBO d lam).eval (Function.uncurry (validQuditEquivValidQubit N x).1) =
        quditDiagEnergy d p x.1 ∧
      (validQuditEquivValidQubit N
        ⟨cyclicShift x.1, (isValidTour_cyclicShift x.1).mpr x.2⟩).1 =
        Matrix.of fun i α ↦ (validQuditEquivValidQubit N x).1 i (nextPos α) := by
  let π : Equiv.Perm (Fin N) := Equiv.ofBijective x.1 x.2.bijective
  have hval : (validQuditEquivValidQubit N x).1 = permOneHot π := rfl
  have hmat : (validQuditEquivValidQubit N x).1 = Matrix.of (fun i α ↦ decide (x.1 α = i)) := by
    ext i α
    rw [hval, permOneHot_entry]
    rfl
  refine ⟨hmat, ?_, ?_⟩
  · rw [hval, eval_tspQUBO_permOneHot, quditDiagEnergy_of_isValidTour d p x.2]
    rfl
  · ext i α
    change permOneHot (Equiv.ofBijective (cyclicShift x.1) _) i α =
      permOneHot π i (nextPos α)
    rw [permOneHot_entry, permOneHot_entry]
    simp [π, cyclicShift_apply]

/-! ### 3. Appendix B: RBM and 1D Periodic CNN Neural Quantum States (`70060.tex:251–260`) -/

/-- Complex-valued parameters `(a, b, W)` of a Restricted Boltzmann Machine (RBM) neural quantum
state with visible spin indices `ι` and `nH` hidden neurons (`70060.tex:252–255`). -/
@[ext]
structure RBMParams (ι : Type*) (nH : ℕ) where
  /-- Visible bias vector `a_j ∈ ℂ`. -/
  visBias : ι → ℂ
  /-- Hidden bias vector `b_ℓ ∈ ℂ`. -/
  hidBias : Fin nH → ℂ
  /-- Visible–hidden connection matrix `W_{ℓ,j} ∈ ℂ`. -/
  weights : Matrix (Fin nH) ι ℂ

/-- RBM wavefunction coefficient
`ψ_{θ_RBM}(σ) = exp(∑_j a_j σ_j) ∏_{ℓ=1}^{N_H} 2 cosh(b_ℓ + ∑_j W_{ℓ,j} σ_j)`
(`70060.tex:253`, Fig. B.1a). -/
noncomputable def RBMParams.psi {ι : Type*} [Fintype ι] {nH : ℕ} (θ : RBMParams ι nH)
    (z : ι → Bool) : ℂ :=
  Complex.exp (∑ j : ι, θ.visBias j * boolSpin (z j)) *
    ∏ l : Fin nH, (2 * Complex.cosh (θ.hidBias l + ∑ j : ι, θ.weights l j * boolSpin (z j)))

/-- Exact hidden-spin marginalization identity: `θ.psi z` equals the sum over all hidden spin
configurations `h ∈ {-1, 1}^{N_H}` of the joint Boltzmann amplitude
`exp(∑_j a_j σ_j + ∑_ℓ b_ℓ h_ℓ + ∑_{ℓ,j} W_{ℓ,j} h_ℓ σ_j)` (`70060.tex:253`). -/
theorem rbm_psi_eq_sum_hidden {ι : Type*} [Fintype ι] {nH : ℕ} (θ : RBMParams ι nH)
    (z : ι → Bool) :
    θ.psi z =
      ∑ h : Fin nH → Bool,
        Complex.exp
          ((∑ j : ι, θ.visBias j * boolSpin (z j)) +
            (∑ l : Fin nH, θ.hidBias l * boolSpin (h l)) +
            ∑ l : Fin nH, ∑ j : ι, θ.weights l j * boolSpin (h l) * boolSpin (z j)) := by
  have htwo_cosh : ∀ w : ℂ, 2 * Complex.cosh w = ∑ b : Bool, Complex.exp (w * boolSpin b) := by
    intro w
    rw [Complex.cosh, Fintype.sum_bool]
    simp only [boolSpin_true, mul_one, boolSpin_false, mul_neg]
    ring
  unfold RBMParams.psi
  simp_rw [htwo_cosh]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have hsum :
      ∑ l : Fin nH, (θ.hidBias l + ∑ j : ι, θ.weights l j * boolSpin (z j)) * boolSpin (h l) =
        (∑ l : Fin nH, θ.hidBias l * boolSpin (h l)) +
          ∑ l : Fin nH, ∑ j : ι, θ.weights l j * boolSpin (h l) * boolSpin (z j) := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, add_assoc]

/-- Rectified linear unit `g(x) = max(0, x)` (`70060.tex:259`). -/
def relu (x : ℝ) : ℝ :=
  max 0 x

/-- Split complex rectified linear unit applying `relu` to real and imaginary parts
(`70060.tex:241, 259`). -/
def complexRelu (z : ℂ) : ℂ :=
  ⟨relu z.re, relu z.im⟩

/-- Parameters of the 1D periodic-padding Convolutional Neural Network (CNN) neural quantum state
with `nF` channels and kernel size `nK`, followed by sum-reduction pooling and a single-output
fully connected layer returning `log ψ_{θ_CNN}(n)` (`70060.tex:255–260`, Fig. B.1b). -/
@[ext]
structure PeriodicCNNParams (nF nK : ℕ) where
  /-- Convolutional filter matrix `W_{k,f} ∈ ℂ` (`k ∈ {1,…,K}`, `f ∈ {1,…,F}`). -/
  filter : Matrix (Fin nK) (Fin nF) ℂ
  /-- Convolutional channel bias vector `b_f ∈ ℂ`. -/
  bias : Fin nF → ℂ
  /-- Elementwise activation function `g : ℂ → ℂ` (e.g. `complexRelu`). -/
  activation : ℂ → ℂ
  /-- Fully connected output weights `v_f ∈ ℂ`. -/
  outWeight : Fin nF → ℂ
  /-- Fully connected output bias `v_0 ∈ ℂ`. -/
  outBias : ℂ

/-- Output matrix `O_{i,f} = g(∑_{k=1}^K W_{k,f} n_{(i+k) mod N} + b_f)` of the 1D periodic-padding
convolutional layer (`70060.tex:257`), where `1`-indexed city occupations are `(n_m.val + 1 : ℂ)`.
-/
def PeriodicCNNParams.convOutput {N nF nK : ℕ} [NeZero N] (θ : PeriodicCNNParams nF nK)
    (n : Fin N → Fin N) : Matrix (Fin N) (Fin nF) ℂ :=
  Matrix.of fun i f ↦
    θ.activation
      ((∑ k : Fin nK,
          θ.filter k f *
            (((n ⟨(i.val + (k.val + 1)) % N, Nat.mod_lt _ (NeZero.pos N)⟩).val + 1 : ℕ) : ℂ)) +
        θ.bias f)

/-- Sum-reduced channel vector `o_f = ∑_i O_{i,f}` (`70060.tex:259`). -/
def PeriodicCNNParams.pooled {N nF nK : ℕ} [NeZero N] (θ : PeriodicCNNParams nF nK)
    (n : Fin N → Fin N) (f : Fin nF) : ℂ :=
  ∑ i : Fin N, θ.convOutput n i f

/-- Fully connected single-neuron output returning `log ψ_{θ_CNN}(n)` (`70060.tex:259`). -/
def PeriodicCNNParams.logPsi {N nF nK : ℕ} [NeZero N] (θ : PeriodicCNNParams nF nK)
    (n : Fin N → Fin N) : ℂ :=
  (∑ f : Fin nF, θ.outWeight f * θ.pooled n f) + θ.outBias

/-- CNN wavefunction coefficient `ψ_{θ_CNN}(n) = exp(logPsi θ n)` (`70060.tex:259`). -/
noncomputable def PeriodicCNNParams.psi {N nF nK : ℕ} [NeZero N] (θ : PeriodicCNNParams nF nK)
    (n : Fin N → Fin N) : ℂ :=
  Complex.exp (θ.logPsi n)

/-- Many-qudit neural quantum state `|Ψ_{θ_CNN}⟩ = ∑_n ψ_{θ_CNN}(n) |n⟩` in `QuditTSPSpace N`
(`70060.tex:211, 245, 259`). -/
noncomputable def PeriodicCNNParams.wavefunction {N nF nK : ℕ} [NeZero N]
    (θ : PeriodicCNNParams nF nK) : QuditTSPSpace N :=
  WithLp.toLp 2 (θ.psi (N := N))

/-- Shift equivariance of the periodic convolutional layer: `O_{i,f}(T n) = O_{(i+1) mod N, f}(n)`.
-/
theorem PeriodicCNNParams.convOutput_cyclicShift {N nF nK : ℕ} [NeZero N]
    (θ : PeriodicCNNParams nF nK) (n : Fin N → Fin N) (i : Fin N) (f : Fin nF) :
    θ.convOutput (cyclicShift n) i f = θ.convOutput n (nextPos i) f := by
  simp only [convOutput, Matrix.of_apply, cyclicShift_apply, val_nextPos]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hidx : (⟨((i.val + 1) % N + (k.val + 1)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) =
      nextPos ⟨(i.val + (k.val + 1)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
    apply Fin.ext
    simp only [val_nextPos, Nat.mod_add_mod]
    congr 1
    omega
  rw [hidx]

/-- Sum-pooling renders `pooled`, `logPsi`, and `psi` strictly invariant under cyclic tour shifts
(`70060.tex:169, 248, 257–260`). -/
@[simp]
theorem PeriodicCNNParams.psi_cyclicShift {N nF nK : ℕ} [NeZero N] (θ : PeriodicCNNParams nF nK)
    (n : Fin N → Fin N) : θ.psi (cyclicShift n) = θ.psi n := by
  have hpool : ∀ f : Fin nF, θ.pooled (cyclicShift n) f = θ.pooled n f := fun f ↦ by
    unfold pooled
    simp_rw [θ.convOutput_cyclicShift]
    simpa only [nextPosEquiv_apply] using
      Equiv.sum_comp (nextPosEquiv N) fun i ↦ θ.convOutput n i f
  simp only [psi, logPsi, hpool]

/-- Every periodic CNN wavefunction is nonzero (every amplitude `exp(logPsi)` is nonzero). -/
theorem PeriodicCNNParams.wavefunction_ne_zero {N nF nK : ℕ} [NeZero N]
    (θ : PeriodicCNNParams nF nK) : θ.wavefunction (N := N) ≠ 0 := by
  intro h
  have := congr_fun (congr_arg WithLp.ofLp h) (fun _ ↦ ⟨0, NeZero.pos N⟩)
  exact Complex.exp_ne_zero _ this

/-- **Strict quantum translational invariance of the 1D periodic CNN neural quantum state**
(`70060.tex:169, 248, 257–260`): for every architecture `(nF, nK)` and parameter tuple `θ`
(including `activation := complexRelu`), `T̂ |Ψ_{θ_CNN}⟩ = |Ψ_{θ_CNN}⟩`, and `|Ψ_{θ_CNN}⟩` satisfies
the exact variational bound `optTourLength d ≤ Re ⟨Ĥ_diag⟩_{Ψ_{θ_CNN}}`. -/
theorem quditShiftOp_cnn_wavefunction {N nF nK : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    {p : ℝ} (hp : optTourLength d ≤ p) (θ : PeriodicCNNParams nF nK) :
    quditShiftOp N (θ.wavefunction (N := N)) = θ.wavefunction (N := N) ∧
      optTourLength d ≤ (vmcExpectation (diagQuditHamiltonian d p) (θ.wavefunction (N :=
        N))).re := by
  refine ⟨?_, ?_⟩
  · ext m
    change θ.psi ((cyclicShiftEquiv N).symm m) = θ.psi m
    have := θ.psi_cyclicShift ((cyclicShiftEquiv N).symm m)
    have happ : cyclicShift ((cyclicShiftEquiv N).symm m) = m :=
      Equiv.apply_symm_apply (cyclicShiftEquiv N) m
    rw [happ] at this
    exact this.symm
  · rw [← minEigenval_diagQuditHamiltonian d hp]
    exact minEigenval_le_re_vmcExpectation (isHermitian_diagQuditHamiltonian d p)
      θ.wavefunction_ne_zero

/-- Unconditional concrete ReLU-CNN non-vacuity witness on the 4-city linear TSP (Fig. B.1b,
`70060.tex:241, 257–260`): a nontrivial multi-channel ReLU CNN wavefunction on `QuditTSPSpace 4` is
nonzero, non-constant across configurations, strictly invariant under `quditShiftOp 4`, and obeys
both the VMC local-energy identity Eq. (6) and the variational bound `6 ≤ Re ⟨Ĥ⟩_Ψ`. -/
theorem relu_cnn_fin4_nonvacuity :
    ∃ θ : PeriodicCNNParams 2 2,
      θ.activation = complexRelu ∧
      θ.wavefunction (N := 4) ≠ 0 ∧
      (∃ n₁ n₂ : Fin 4 → Fin 4, θ.psi n₁ ≠ θ.psi n₂) ∧
      quditShiftOp 4 (θ.wavefunction (N := 4)) = θ.wavefunction (N := 4) ∧
      6 ≤ (vmcExpectation (diagQuditHamiltonian (linearDist 4) 10) (θ.wavefunction (N :=
        4))).re := by
  let θ : PeriodicCNNParams 2 2 :=
    { filter := Matrix.of fun _ _ ↦ 1
      bias := 0
      activation := complexRelu
      outWeight := fun f ↦ if f = 0 then 1 else 0
      outBias := 0 }
  have hopt4 : optTourLength (linearDist 4) = 6 := by rw [optTourLength_linearDist]; norm_num
  have hmain := quditShiftOp_cnn_wavefunction (linearDist 4) (p := 10) (by linarith) θ
  refine ⟨θ, rfl, θ.wavefunction_ne_zero, ?_, hmain.1, hopt4 ▸ hmain.2⟩
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, ?_⟩
  have hlog : ∀ (c : Fin 4) (hc : (0 : ℝ) ≤ 2 * ((c.val : ℝ) + 1)),
      θ.logPsi (fun _ : Fin 4 ↦ c) = ((8 * ((c.val : ℝ) + 1) : ℝ) : ℂ) := by
    intro c hc
    have hconv : ∀ i : Fin 4, θ.convOutput (fun _ : Fin 4 ↦ c) i 0 =
        ((2 * ((c.val : ℝ) + 1) : ℝ) : ℂ) := by
      intro i
      simp only [θ, PeriodicCNNParams.convOutput, Matrix.of_apply, Fin.sum_univ_two, one_mul,
        Pi.zero_apply, add_zero, Nat.cast_add, Nat.cast_one, complexRelu, relu]
      have hre : ((((c.val : ℂ) + 1) + ((c.val : ℂ) + 1)).re) = 2 * ((c.val : ℝ) + 1) := by
        simp; ring
      have him : ((((c.val : ℂ) + 1) + ((c.val : ℂ) + 1)).im) = 0 := by simp
      apply Complex.ext <;> simp [hre, him, max_eq_right hc]
    simp only [θ, PeriodicCNNParams.logPsi, PeriodicCNNParams.pooled, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, one_mul, one_ne_zero, zero_mul, add_zero, Fin.sum_univ_four, hconv]
    push_cast; ring
  have h0 : θ.psi (fun _ : Fin 4 ↦ 0) = ((Real.exp 8 : ℝ) : ℂ) := by
    rw [PeriodicCNNParams.psi, hlog 0 (by norm_num), Complex.ofReal_exp]; norm_num
  have h1 : θ.psi (fun _ : Fin 4 ↦ 1) = ((Real.exp 16 : ℝ) : ℂ) := by
    rw [PeriodicCNNParams.psi, hlog 1 (by norm_num), Complex.ofReal_exp]; norm_num
  rw [h0, h1]
  intro heq
  have : Real.exp 8 = Real.exp 16 := Complex.ofReal_injective heq
  have := Real.exp_injective this
  norm_num at this

end Papers.arxiv_2102_13298
